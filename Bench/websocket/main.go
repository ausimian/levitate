// Command websocket measures a WebSocket echo server under closed-loop load from a range of client
// counts. See README.md.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"time"
)

const defaultScenarios = "binary:128:1,10,100,1000,5000 binary:65536:1,10,100,1000 " +
	"binary:1024:100 text:1024:100 binary:1048576:10"

// report is everything a benchmark measured, and where.
type report struct {
	Date     string  `json:"date"`
	Commit   string  `json:"commit"`
	Lean     string  `json:"lean"`
	Go       string  `json:"go"`
	OS       string  `json:"os"`
	CPU      string  `json:"cpu"`
	Cores    int     `json:"cores"`
	Load     string  `json:"load_average_at_start"`
	Warmup   float64 `json:"warmup_seconds"`
	Duration float64 `json:"duration_seconds"`
	Rows     []row   `json:"scenarios"`
}

// row is one scenario's runs.
type row struct {
	scenario
	Server    []result `json:"server"`
	Reference []result `json:"reference,omitempty"`
}

func main() {
	if len(os.Args) == 2 && os.Args[1] == "echo" {
		if err := serveEcho(); err != nil {
			fatal(err)
		}
		return
	}
	var (
		path = flag.String("server", "../../.lake/build/bin/websocket-echo",
			"the echo server: run with a port and the most connections to accept, 0 for either")
		list = flag.String("scenarios", defaultScenarios,
			"what to run: kind:bytes:clients[,clients...], separated by spaces")
		warmup    = flag.Duration("warmup", 500*time.Millisecond, "how long to run before measuring, at least")
		duration  = flag.Duration("duration", 2*time.Second, "how long to measure for, at least")
		runs      = flag.Int("runs", 3, "how many times to run each scenario")
		reference = flag.Bool("reference", true, "also run each scenario once against the reference server")
		jsonPath  = flag.String("json", "", "write every run's results to this file")
	)
	flag.Parse()
	scenarios, err := parseScenarios(*list)
	if err != nil {
		fatal(err)
	}
	if *runs < 1 || *duration <= 0 || flag.NArg() > 0 {
		flag.Usage()
		os.Exit(2)
	}
	self, err := os.Executable()
	if err != nil {
		fatal(err)
	}

	rep := describe()
	rep.Warmup, rep.Duration = warmup.Seconds(), duration.Seconds()
	for _, sc := range scenarios {
		rep.Rows = append(rep.Rows, row{scenario: sc})
	}
	// Every scenario runs once before any runs again, so that a slow spell on the machine does not
	// fall on all of one scenario's runs.
	for n := range *runs {
		for i := range rep.Rows {
			r := &rep.Rows[i]
			measure := func(name string, results *[]result, command ...string) {
				res, err := run(command, r.scenario, *warmup, *duration)
				if err != nil {
					fatal(fmt.Errorf("%s, %s: %w", r.scenario, name, err))
				}
				fmt.Fprintf(os.Stderr, "run %d/%d  %-20s %-9s %9.0f msg/s  p50 %.0f µs  p99 %.0f µs\n",
					n+1, *runs, r.scenario, name, res.PerSecond, res.P50, res.P99)
				// Each client always has one message under way, so the rate times the mean latency
				// is the number of clients, unless the window was too short or time was lost.
				if busy := res.PerSecond * res.Mean / 1e6 / float64(r.Clients); busy < 0.95 || busy > 1.05 {
					fmt.Fprintf(os.Stderr, "warning: the rate and latency account for %.0f%% of the clients\n",
						busy*100)
				}
				*results = append(*results, res)
			}
			measure("server", &r.Server, *path, "0", "0")
			if *reference && n == 0 {
				measure("reference", &r.Reference, self, "echo")
			}
		}
	}

	printMarkdown(rep)
	if *jsonPath != "" {
		out, err := json.MarshalIndent(rep, "", "  ")
		if err != nil {
			fatal(err)
		}
		if err := os.WriteFile(*jsonPath, append(out, '\n'), 0o644); err != nil {
			fatal(err)
		}
	}
}

func fatal(err error) {
	fmt.Fprintln(os.Stderr, "error:", err)
	os.Exit(1)
}

func parseScenarios(list string) ([]scenario, error) {
	var scenarios []scenario
	for _, field := range strings.Fields(list) {
		parts := strings.Split(field, ":")
		if len(parts) != 3 || parts[0] != "binary" && parts[0] != "text" {
			return nil, fmt.Errorf("%q is not kind:bytes:clients, with binary or text for kind", field)
		}
		size, err := strconv.Atoi(parts[1])
		if err != nil || size < 0 {
			return nil, fmt.Errorf("%q: %q is not a message size", field, parts[1])
		}
		for _, count := range strings.Split(parts[2], ",") {
			clients, err := strconv.Atoi(count)
			if err != nil || clients < 1 {
				return nil, fmt.Errorf("%q: %q is not a number of clients", field, count)
			}
			scenarios = append(scenarios, scenario{parts[0], size, clients})
		}
	}
	if len(scenarios) == 0 {
		return nil, fmt.Errorf("no scenarios")
	}
	return scenarios, nil
}

// describe says what is measured, and on what. What a command cannot tell is left empty.
func describe() report {
	output := func(name string, args ...string) string {
		out, _ := exec.Command(name, args...).Output()
		return strings.TrimSpace(string(out))
	}
	rep := report{
		Date: time.Now().Format(time.DateOnly), Commit: output("git", "describe", "--always", "--dirty"),
		Go: runtime.Version(), Cores: runtime.NumCPU(), OS: output("uname", "-srm"),
	}
	toolchain, _ := os.ReadFile("../../lean-toolchain")
	rep.Lean = strings.TrimSpace(string(toolchain))
	if runtime.GOOS == "darwin" {
		rep.CPU = output("sysctl", "-n", "machdep.cpu.brand_string")
		rep.Load = strings.Trim(output("sysctl", "-n", "vm.loadavg"), "{} ")
	} else {
		rep.CPU = output("sh", "-c", "sed -n 's/^model name[^:]*: //p' /proc/cpuinfo | head -1")
		rep.Load = output("cut", "-d ", "-f1-3", "/proc/loadavg")
	}
	return rep
}

// median is the median over runs of what f picks.
func median(results []result, f func(result) float64) float64 {
	if len(results) == 0 {
		return 0
	}
	values := pick(results, f)
	mid := len(values) / 2
	if len(values)%2 == 0 {
		return (values[mid-1] + values[mid]) / 2
	}
	return values[mid]
}

func pick(results []result, f func(result) float64) []float64 {
	values := make([]float64, len(results))
	for i, r := range results {
		values[i] = f(r)
	}
	slices.Sort(values)
	return values
}

func perSecond(r result) float64 { return r.PerSecond }

func printMarkdown(rep report) {
	runs := len(rep.Rows[0].Server)
	fmt.Printf("Measured %s at `%s`: %s, Lean `%s`, %s, %d cores, %s. Load average at the start: %s.\n"+
		"Medians of %d runs of at least %gs each; the reference server ran once.\n\n", rep.Date, rep.Commit, rep.CPU, rep.Lean, rep.Go,
		rep.Cores, rep.OS, rep.Load, runs, rep.Duration)

	fmt.Println("| Message | Clients | Messages/s | Range | MiB/s | p50 | p99 | p99.9 | Max | " +
		"Server cores | CPU/message | Client cores | Reference messages/s |")
	fmt.Println("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
	for _, r := range rep.Rows {
		rate := median(r.Server, perSecond)
		rates := pick(r.Server, perSecond)
		cores := median(r.Server, func(r result) float64 { return r.ServerCores })
		ref := "–"
		if len(r.Reference) > 0 {
			ref = thousands(median(r.Reference, perSecond))
		}
		fmt.Printf("| %s %s | %s | %s | %s–%s | %.1f | %s | %s | %s | %s | %.1f | %s | %.1f | %s |\n",
			bytesText(r.Size), r.Kind, thousands(float64(r.Clients)), thousands(rate),
			thousands(rates[0]), thousands(rates[len(rates)-1]), rate*float64(r.Size)/(1<<20),
			latency(median(r.Server, func(r result) float64 { return r.P50 })),
			latency(median(r.Server, func(r result) float64 { return r.P99 })),
			latency(median(r.Server, func(r result) float64 { return r.P999 })),
			latency(median(r.Server, func(r result) float64 { return r.Max })),
			cores, latency(cores/rate*1e6),
			median(r.Server, func(r result) float64 { return r.ClientCores }), ref)
	}

	fmt.Printf("\nConnecting, with up to %d handshakes at once, and the server's memory:\n\n", dialsAtOnce)
	fmt.Println("| Message | Clients | Handshakes/s | p50 | p99 | Idle memory | Idle memory/client | Peak memory |")
	fmt.Println("|---|--:|--:|--:|--:|--:|--:|--:|")
	for _, r := range rep.Rows {
		if r.Clients < 1000 {
			continue // Too few to say much.
		}
		idle := median(r.Server, func(r result) float64 { return float64(r.IdleRSS) })
		start := median(r.Server, func(r result) float64 { return float64(r.StartRSS) })
		fmt.Printf("| %s %s | %s | %s | %s | %s | %.0f MiB | %.1f KiB | %.0f MiB |\n",
			bytesText(r.Size), r.Kind, thousands(float64(r.Clients)),
			thousands(median(r.Server, func(r result) float64 { return r.HandshakePerSecond })),
			latency(median(r.Server, func(r result) float64 { return r.HandshakeP50 })),
			latency(median(r.Server, func(r result) float64 { return r.HandshakeP99 })),
			idle/(1<<20), (idle-start)/float64(r.Clients)/(1<<10),
			median(r.Server, func(r result) float64 { return float64(r.PeakRSS) })/(1<<20))
	}
}

func bytesText(n int) string {
	switch {
	case n >= 1<<20 && n%(1<<20) == 0:
		return fmt.Sprintf("%d MiB", n>>20)
	case n >= 1<<10 && n%(1<<10) == 0:
		return fmt.Sprintf("%d KiB", n>>10)
	default:
		return fmt.Sprintf("%d B", n)
	}
}

// latency shows microseconds with three significant digits or so.
func latency(us float64) string {
	switch {
	case us < 100:
		return fmt.Sprintf("%.1f µs", us)
	case us < 1000:
		return fmt.Sprintf("%.0f µs", us)
	case us < 100_000:
		return fmt.Sprintf("%.1f ms", us/1000)
	default:
		return fmt.Sprintf("%.0f ms", us/1000)
	}
}

func thousands(n float64) string {
	s := fmt.Sprintf("%.0f", n)
	for i := len(s) - 3; i > 0; i -= 3 {
		s = s[:i] + "," + s[i:]
	}
	return s
}
