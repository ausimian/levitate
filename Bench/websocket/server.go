package main

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"os"
	"os/exec"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"time"
)

// server is an echo server in a process of its own, on an ephemeral port. It shuts down when its
// standard input ends.
type server struct {
	cmd    *exec.Cmd
	stdin  io.Closer
	stderr bytes.Buffer
	addr   string
}

func startServer(command []string) (*server, error) {
	s := &server{cmd: exec.Command(command[0], command[1:]...)}
	s.cmd.Stderr = &s.stderr
	stdin, err := s.cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	s.stdin = stdin
	stdout, err := s.cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	if err := s.cmd.Start(); err != nil {
		return nil, err
	}
	line, err := bufio.NewReader(stdout).ReadString('\n')
	port, ok := strings.CutPrefix(strings.TrimSpace(line), "listening on ")
	if err != nil || !ok {
		s.kill()
		return nil, fmt.Errorf("%s did not start: %q %s", command[0], line, s.stderr.String())
	}
	s.addr = "127.0.0.1:" + port
	return s, nil
}

func (s *server) kill() {
	s.cmd.Process.Kill()
	s.cmd.Wait()
}

// stop shuts the server down, and returns the most memory it was resident in, in bytes.
func (s *server) stop() (peakRSS int64, err error) {
	s.stdin.Close()
	timer := time.AfterFunc(30*time.Second, func() { s.cmd.Process.Kill() })
	defer timer.Stop()
	if err := s.cmd.Wait(); err != nil {
		return 0, fmt.Errorf("the server failed: %w: %s", err, s.stderr.String())
	}
	if s.stderr.Len() > 0 {
		return 0, fmt.Errorf("the server reported: %s", s.stderr.String())
	}
	peakRSS = s.cmd.ProcessState.SysUsage().(*syscall.Rusage).Maxrss
	if runtime.GOOS != "darwin" {
		peakRSS *= 1024 // Kilobytes everywhere but on macOS.
	}
	return peakRSS, nil
}

// usage is what the server has used so far.
type usage struct {
	at  time.Time
	cpu time.Duration // User and system time.
	rss int64         // Resident now, in bytes.
}

func (s *server) usage() (usage, error) {
	pid := strconv.Itoa(s.cmd.Process.Pid)
	if runtime.GOOS == "linux" {
		return linuxUsage(pid)
	}
	out, err := exec.Command("ps", "-o", "time=,rss=", "-p", pid).Output()
	if err != nil {
		return usage{}, fmt.Errorf("ps: %w", err)
	}
	fields := strings.Fields(string(out))
	if len(fields) != 2 {
		return usage{}, fmt.Errorf("ps printed %q", out)
	}
	// The time is [hours:]minutes:seconds, with hundredths on macOS.
	var seconds float64
	for _, part := range strings.Split(fields[0], ":") {
		n, err := strconv.ParseFloat(part, 64)
		if err != nil {
			return usage{}, fmt.Errorf("ps printed %q", out)
		}
		seconds = seconds*60 + n
	}
	rss, err := strconv.ParseInt(fields[1], 10, 64)
	return usage{time.Now(), time.Duration(seconds * float64(time.Second)), rss * 1024}, err
}

// linuxUsage reads /proc, since Linux's ps gives the time in whole seconds.
func linuxUsage(pid string) (usage, error) {
	stat, err := os.ReadFile("/proc/" + pid + "/stat")
	if err != nil {
		return usage{}, err
	}
	// The command's name, in parentheses, may hold spaces. User and system time are fields 14 and
	// 15, in hundredths of a second, and the resident pages field 24.
	fields := strings.Fields(string(stat[bytes.LastIndexByte(stat, ')')+1:]))
	var n [3]int64
	for i, field := range []int{14, 15, 24} {
		if n[i], err = strconv.ParseInt(fields[field-3], 10, 64); err != nil {
			return usage{}, err
		}
	}
	return usage{time.Now(), time.Duration(n[0]+n[1]) * 10 * time.Millisecond,
		n[2] * int64(os.Getpagesize())}, nil
}

// ownCPU is the user and system time this process, the load generator, has used.
func ownCPU() time.Duration {
	var r syscall.Rusage
	syscall.Getrusage(syscall.RUSAGE_SELF, &r)
	return time.Duration(r.Utime.Nano() + r.Stime.Nano())
}
