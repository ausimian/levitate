# WebSocket benchmark

Measures the WebSocket echo server, `Interop/EchoServer.lean`, under load from a range of client
counts. It needs Go 1.24 or later, and nothing outside its standard library. From the repository
root:

```
lake build websocket-echo
go run -C Bench/websocket .
```

It takes about three minutes, prints Markdown tables, and with `-json FILE` also writes every run's
results. `-h` lists the options. To run only some scenarios, name them as
`kind:bytes:clients[,clients...]`:

```
go run -C Bench/websocket . -scenarios "binary:128:1,100 text:4096:10"
```

The server gets the benchmark's environment, so `LEAN_NUM_THREADS=2 go run -C Bench/websocket .`
measures it with two worker threads. It is started with no limit on connections, where the HTTP
server's default is 1024; a server named with `-server` must take the same arguments.

[baseline.md](baseline.md) and [baseline.json](baseline.json) hold the first results. Compare with
them only on the same machine, and close other programs first: the load average in the report shows
how busy the machine was.

## What it measures

Each client opens a connection, sends a message, waits for its echo, checks it, and sends the
message again: it always has one message under way. The clients all connect before anything is timed,
and the window measured opens only once each has had an echo. The window lasts longer than
`-duration` where round trips are slow, to cover at least 20 of them. A dropped connection, a wrong
echo, or anything on the server's standard error fails the benchmark.

Each run starts a new server. The scenarios take turns, so that a slow spell on the machine does not
fall on all the runs of one.

- **Latency** is the round trip, from just before the client writes to after it has checked the
  echo. Clients wait for a slow echo instead of sending more, so the tail is shorter than it would
  be if messages arrived at a fixed rate.
- **Server cores** is the user and system time the server used, over the time that passed.
  **CPU/message** is the same time over the messages echoed.
- **Reference messages/s** is what the same load reaches against a minimal echo server in Go, built
  into the benchmark. It is roughly the most the benchmark can measure here: where levitate comes
  near it, the load generator or the system is the limit.

The clients share the machine with the server and reach it over the loopback interface, so the
results leave out the network and include the clients' use of the CPU.
