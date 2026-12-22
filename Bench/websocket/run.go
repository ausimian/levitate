package main

import (
	"errors"
	"fmt"
	"math"
	"slices"
	"sync"
	"sync/atomic"
	"time"
)

// scenario is a load: clients that each send a message, wait for its echo, and send it again.
type scenario struct {
	Kind    string `json:"kind"` // "binary" or "text"
	Size    int    `json:"size"` // The message's size, in bytes.
	Clients int    `json:"clients"`
}

func (s scenario) String() string {
	return fmt.Sprintf("%s:%d:%d", s.Kind, s.Size, s.Clients)
}

// result is what one run of a scenario measured. Latencies are in microseconds.
type result struct {
	Window    float64 `json:"window_seconds"`
	Messages  int     `json:"messages"`
	PerSecond float64 `json:"messages_per_second"`
	Mean      float64 `json:"latency_mean_us"`
	P50       float64 `json:"latency_p50_us"`
	P99       float64 `json:"latency_p99_us"`
	P999      float64 `json:"latency_p999_us"`
	Max       float64 `json:"latency_max_us"`
	// The CPU cores the server and the load generator kept busy.
	ServerCores float64 `json:"server_cores"`
	ClientCores float64 `json:"client_cores"`
	// How long each opening handshake took, from connecting to the 101 response, with up to
	// dialsAtOnce under way, and how many finished per second.
	HandshakeP50       float64 `json:"handshake_p50_us"`
	HandshakeP99       float64 `json:"handshake_p99_us"`
	HandshakePerSecond float64 `json:"handshakes_per_second"`
	// The server's resident memory in bytes: before any client connects, with all connected and
	// idle, and at its peak.
	StartRSS int64 `json:"rss_start_bytes"`
	IdleRSS  int64 `json:"rss_idle_bytes"`
	PeakRSS  int64 `json:"rss_peak_bytes"`
}

const (
	// Fewer than the 128 connections macOS lets wait to be accepted by default.
	dialsAtOnce = 50
	// Longer than any run should wait for one echo.
	stallTimeout = 60 * time.Second
	// How long an opening handshake may take.
	handshakeTimeout = 10 * time.Second
	// The window lasts at least this many round trips, but is stretched no further than maxWindow.
	// Clients that started together are answered in waves, and a window of only a few waves would
	// count one too many or too few.
	windowRoundTrips = 20
	maxWindow        = 30 * time.Second
)

// run measures one scenario against a server started for it.
func run(command []string, sc scenario, warmup, duration time.Duration) (res result, err error) {
	s, err := startServer(command)
	if err != nil {
		return res, err
	}
	stopped := false
	defer func() {
		if !stopped {
			s.kill()
			if s.stderr.Len() > 0 {
				err = fmt.Errorf("%w; the server reported: %s", err, s.stderr.String())
			}
		}
	}()

	start, err := s.usage()
	if err != nil {
		return res, err
	}
	res.StartRSS = start.rss
	clients, err := connect(s.addr, sc, &res)
	defer func() {
		for _, c := range clients {
			if c != nil {
				c.conn.Close()
			}
		}
	}()
	if err != nil {
		return res, err
	}
	time.Sleep(200 * time.Millisecond)
	idle, err := s.usage()
	if err != nil {
		return res, err
	}
	res.IdleRSS = idle.rss

	if err := load(s, clients, warmup, duration, &res); err != nil {
		return res, err
	}

	if err := each(clients, dialsAtOnce, func(_ int, c *client) error {
		return c.close()
	}); err != nil {
		return res, fmt.Errorf("closing: %w", err)
	}
	stopped = true
	res.PeakRSS, err = s.stop()
	return res, err
}

// connect opens every client's connection, or fails.
func connect(addr string, sc scenario, res *result) ([]*client, error) {
	opcode := byte(opBinary)
	if sc.Kind == "text" {
		opcode = opText
	}
	clients := make([]*client, sc.Clients)
	took := make([]time.Duration, sc.Clients)
	began := time.Now()
	err := each(clients, dialsAtOnce, func(i int, _ *client) error {
		start := time.Now()
		c, err := dial(addr, opcode, sc.Size)
		took[i], clients[i] = time.Since(start), c
		return err
	})
	if err != nil {
		return clients, fmt.Errorf("connecting: %w", err)
	}
	res.HandshakePerSecond = float64(sc.Clients) / time.Since(began).Seconds()
	slices.Sort(took)
	res.HandshakeP50, res.HandshakeP99 = percentile(took, 0.5), percentile(took, 0.99)
	return clients, nil
}

// load has every client send messages, and measures those echoed in a window of time that opens
// once warmup has passed and every client has had an echo. It lasts for duration, or longer if round
// trips are slow.
func load(s *server, clients []*client, warmup, duration time.Duration, res *result) error {
	var (
		base        = time.Now()
		from, until atomic.Int64 // The window, in nanoseconds after base.
		latest      atomic.Int64 // How long the latest round trip before the window took.
		warm        sync.WaitGroup
		failed      = make(chan struct{})
		fail        sync.Once
		samples     = make([][]time.Duration, len(clients))
		done        = make(chan error, 1)
	)
	from.Store(math.MaxInt64)
	until.Store(math.MaxInt64)
	warm.Add(len(clients))
	go func() {
		done <- each(clients, len(clients), func(i int, c *client) error {
			first := true
			c.conn.SetDeadline(time.Now().Add(warmup + max(duration, maxWindow) + stallTimeout))
			for sent := time.Since(base); ; {
				if err := c.roundTrip(); err != nil {
					fail.Do(func() { close(failed) })
					return err
				}
				now := time.Since(base)
				if first {
					first = false
					warm.Done()
				}
				if int64(now) >= until.Load() {
					return nil
				}
				if int64(now) >= from.Load() {
					samples[i] = append(samples[i], now-sent)
				} else {
					latest.Store(int64(now - sent))
				}
				sent = now
			}
		})
	}()

	allWarm := make(chan struct{})
	go func() { warm.Wait(); close(allWarm) }()
	time.Sleep(warmup)
	select {
	case <-allWarm:
	case <-failed:
		until.Store(0)
		return <-done
	}

	duration = max(duration, min(windowRoundTrips*time.Duration(latest.Load()), maxWindow))
	before, err := s.usage()
	if err != nil {
		return err
	}
	ownBefore, opened := ownCPU(), time.Since(base)
	until.Store(int64(opened + duration))
	from.Store(int64(opened))
	time.Sleep(duration - (time.Since(base) - opened))
	ownAfter, closed := ownCPU(), time.Since(base)
	after, err := s.usage()
	if err != nil {
		return err
	}
	if err := <-done; err != nil {
		return err
	}

	var all []time.Duration
	starved := 0
	for _, s := range samples {
		if len(s) == 0 {
			starved++
		}
		all = append(all, s...)
	}
	if starved > 0 {
		return fmt.Errorf("%d clients had no echo within the %v measured: measure for longer",
			starved, duration)
	}
	slices.Sort(all)
	var sum time.Duration
	for _, d := range all {
		sum += d
	}
	res.Window, res.Messages = duration.Seconds(), len(all)
	res.PerSecond = float64(len(all)) / duration.Seconds()
	res.Mean = microseconds(sum) / float64(len(all))
	res.P50, res.P99, res.P999 = percentile(all, 0.5), percentile(all, 0.99), percentile(all, 0.999)
	res.Max = microseconds(all[len(all)-1])
	res.ServerCores = (after.cpu - before.cpu).Seconds() / after.at.Sub(before.at).Seconds()
	res.ClientCores = (ownAfter - ownBefore).Seconds() / (closed - opened).Seconds()
	return nil
}

// each calls f for every client, at most atOnce at a time, and joins the first few errors.
func each(clients []*client, atOnce int, f func(int, *client) error) error {
	var (
		wg   sync.WaitGroup
		mu   sync.Mutex
		errs []error
		next atomic.Int64
	)
	for range min(atOnce, len(clients)) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				i := int(next.Add(1)) - 1
				if i >= len(clients) {
					return
				}
				if err := f(i, clients[i]); err != nil {
					mu.Lock()
					if len(errs) < 3 {
						errs = append(errs, fmt.Errorf("client %d: %w", i, err))
					}
					mu.Unlock()
					return
				}
			}
		}()
	}
	wg.Wait()
	return errors.Join(errs...)
}

// percentile is the smallest of the sorted durations that at least a fraction p are no longer than.
func percentile(sorted []time.Duration, p float64) float64 {
	return microseconds(sorted[max(int(math.Ceil(p*float64(len(sorted))))-1, 0)])
}

func microseconds(d time.Duration) float64 {
	return float64(d) / float64(time.Microsecond)
}
