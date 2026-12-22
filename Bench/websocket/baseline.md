# WebSocket benchmark baseline

The default scenarios, before any tuning. The server libraries are those of commit `a630827`; it is
marked `-dirty` because the benchmark, and the echo server's option to lift its connection limit, were
not committed yet. The machine was a desktop in use, about 20% busy with other programs throughout.

Measured 2026-12-22 at `a630827-dirty`: Apple M4 Pro, Lean `leanprover/lean4:v4.37.1`, go1.26.0, 12 cores, Darwin 27.0.0 arm64. Load average at the start: 3.80 4.38 4.84.
Medians of 3 runs of at least 2s each; the reference server ran once.

| Message | Clients | Messages/s | Range | MiB/s | p50 | p99 | p99.9 | Max | Server cores | CPU/message | Client cores | Reference messages/s |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 128 B binary | 1 | 6,680 | 5,996–6,878 | 0.8 | 148 µs | 218 µs | 339 µs | 998 µs | 1.9 | 285 µs | 0.2 | 54,124 |
| 128 B binary | 10 | 8,784 | 8,476–8,952 | 1.1 | 1.1 ms | 1.8 ms | 2.1 ms | 2.8 ms | 6.9 | 788 µs | 0.4 | 105,671 |
| 128 B binary | 100 | 13,625 | 13,558–13,799 | 1.7 | 7.5 ms | 8.4 ms | 9.5 ms | 11.2 ms | 7.3 | 537 µs | 0.5 | 139,121 |
| 128 B binary | 1,000 | 13,323 | 13,302–13,398 | 1.6 | 75.0 ms | 85.9 ms | 87.7 ms | 88.7 ms | 7.9 | 593 µs | 0.4 | 135,400 |
| 128 B binary | 5,000 | 13,303 | 13,063–13,392 | 1.6 | 378 ms | 420 ms | 422 ms | 429 ms | 7.9 | 595 µs | 0.4 | 100,324 |
| 64 KiB binary | 1 | 2,316 | 2,298–2,403 | 144.7 | 424 µs | 535 µs | 900 µs | 2.3 ms | 1.4 | 612 µs | 0.1 | 19,046 |
| 64 KiB binary | 10 | 5,489 | 5,117–5,490 | 343.1 | 1.8 ms | 2.7 ms | 3.5 ms | 4.7 ms | 7.2 | 1.3 ms | 0.3 | 59,391 |
| 64 KiB binary | 100 | 8,030 | 7,949–8,289 | 501.8 | 12.5 ms | 15.0 ms | 17.4 ms | 19.3 ms | 7.6 | 952 µs | 0.4 | 56,879 |
| 64 KiB binary | 1,000 | 7,600 | 7,504–7,639 | 475.0 | 134 ms | 138 ms | 140 ms | 143 ms | 7.4 | 974 µs | 0.4 | 41,902 |
| 1 KiB binary | 100 | 13,546 | 13,395–13,598 | 13.2 | 7.5 ms | 8.3 ms | 8.6 ms | 9.1 ms | 7.5 | 554 µs | 0.5 | 139,139 |
| 1 KiB text | 100 | 13,456 | 13,346–13,682 | 13.1 | 7.6 ms | 8.5 ms | 10.0 ms | 10.8 ms | 7.5 | 555 µs | 0.5 | 138,540 |
| 1 MiB binary | 10 | 690 | 678–695 | 689.5 | 14.5 ms | 18.7 ms | 20.2 ms | 20.6 ms | 7.4 | 10.8 ms | 0.3 | 5,450 |

Connecting, with up to 50 handshakes at once, and the server's memory:

| Message | Clients | Handshakes/s | p50 | p99 | Idle memory | Idle memory/client | Peak memory |
|---|--:|--:|--:|--:|--:|--:|--:|
| 128 B binary | 1,000 | 4,982 | 9.8 ms | 12.0 ms | 15 MiB | 11.2 KiB | 30 MiB |
| 128 B binary | 5,000 | 5,142 | 9.7 ms | 11.8 ms | 47 MiB | 8.8 KiB | 78 MiB |
| 64 KiB binary | 1,000 | 5,056 | 9.8 ms | 11.5 ms | 15 MiB | 11.3 KiB | 211 MiB |

## Worker threads

The Lean runtime starts a worker thread per core, 12 here. Setting `LEAN_NUM_THREADS=2` for the
server changes the results (medians of 3 runs of 1s, on the same day):

| Message | Clients | Messages/s, 12 threads | Messages/s, 2 threads | CPU/message, 12 threads | CPU/message, 2 threads |
|---|--:|--:|--:|--:|--:|
| 128 B binary | 100 | 13,738 | 20,673 | 546 µs | 93.6 µs |
| 128 B binary | 1,000 | 13,542 | 20,783 | 603 µs | 92.1 µs |
| 64 KiB binary | 1 | 2,260 | 2,855 | 679 µs | 370 µs |
| 64 KiB binary | 100 | 8,222 | 6,192 | 926 µs | 332 µs |

A stack sample of the server with 12 threads and 100 clients sending 128 B messages shows its threads
mostly waiting for two mutexes in the Lean runtime: about 45% of the waits are for the event loop's
(`lean::event_loop::lock`) and about 50% for the task manager's.
