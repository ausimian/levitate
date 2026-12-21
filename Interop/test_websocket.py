"""Interoperability tests: Python's `websockets` client against the WebSocket echo server.

Run from the repository root after `lake build websocket-echo`:

    python3 -m unittest Interop/test_websocket.py

Set ECHO_SERVER to use another build of the server.
"""

import base64
import os
import socket
import struct
import subprocess
import time
import unittest

from websockets.exceptions import ConnectionClosedOK, InvalidStatus
from websockets.sync.client import connect

SERVER = os.environ.get("ECHO_SERVER", ".lake/build/bin/websocket-echo")
TIMEOUT = 10


class EchoServer:
    """An echo server on an ephemeral port, which shuts down when its standard input ends."""

    def __init__(self):
        self.process = subprocess.Popen(
            [SERVER], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )
        line = self.process.stdout.readline()
        if not line.startswith("listening on "):
            self.process.kill()
            raise RuntimeError(f"the echo server did not start: {line!r}")
        self.port = int(line.split()[-1])

    def url(self, path="/"):
        return f"ws://127.0.0.1:{self.port}{path}"

    def shutdown(self):
        """Ends the server's standard input and returns its exit code."""
        if not self.process.stdin.closed:
            self.process.stdin.close()
        try:
            return self.process.wait(TIMEOUT)
        except subprocess.TimeoutExpired:
            self.process.kill()
            raise
        finally:
            self.process.stdout.close()


def raw_request(port, request, extra=b"", done=lambda data: False):
    """Sends `request` and `extra` in one write on a raw socket; returns what was read once `done`
    holds of it or the server closes, failing after TIMEOUT seconds."""
    deadline = time.monotonic() + TIMEOUT
    with socket.create_connection(("127.0.0.1", port), timeout=TIMEOUT) as sock:
        sock.sendall(request + extra)
        data = b""
        while not done(data):
            sock.settimeout(max(deadline - time.monotonic(), 0.01))
            if not (chunk := sock.recv(65536)):
                break
            data += chunk
        return data


def upgrade_request(version="13", key=None):
    key = key or base64.b64encode(os.urandom(16)).decode()
    return (
        "GET / HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: {version}\r\n\r\n"
    ).encode()


def masked_frame(opcode, payload, fin=True):
    """A client frame: masked, with a payload under 126 bytes."""
    mask = os.urandom(4)
    masked = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
    return struct.pack("!BB", (0x80 if fin else 0) | opcode, 0x80 | len(payload)) + mask + masked


class EchoTests(unittest.TestCase):
    def setUp(self):
        self.server = EchoServer()

    def tearDown(self):
        self.assertEqual(self.server.shutdown(), 0)

    def test_text_echo(self):
        with connect(self.server.url()) as ws:
            ws.send("hello, levitate")
            self.assertEqual(ws.recv(TIMEOUT), "hello, levitate")
            ws.send("héllo ✓")
            self.assertEqual(ws.recv(TIMEOUT), "héllo ✓")

    def test_binary_echo(self):
        with connect(self.server.url()) as ws:
            data = bytes(range(256)) * 4
            ws.send(data)
            self.assertEqual(ws.recv(TIMEOUT), data)

    def test_large_message(self):
        with connect(self.server.url(), max_size=None) as ws:
            data = os.urandom(1 << 20)
            ws.send(data)
            self.assertEqual(ws.recv(TIMEOUT), data)

    def test_fragmented_messages(self):
        with connect(self.server.url()) as ws:
            ws.send(["Hel", "lo, ", "world"])
            self.assertEqual(ws.recv(TIMEOUT), "Hello, world")
            ws.send([b"\x00\x01", b"\x02"])
            self.assertEqual(ws.recv(TIMEOUT), b"\x00\x01\x02")

    def test_ping_pong(self):
        with connect(self.server.url()) as ws:
            pong = ws.ping(b"are you there")
            self.assertTrue(pong.wait(TIMEOUT))

    def test_client_close(self):
        ws = connect(self.server.url())
        ws.send("bye")
        self.assertEqual(ws.recv(TIMEOUT), "bye")
        ws.close(1000, "done")
        self.assertIsNotNone(ws.protocol.close_rcvd)
        self.assertEqual(ws.protocol.close_rcvd.code, 1000)

    def test_server_close(self):
        with connect(self.server.url("/close")) as ws:
            ws.send("once")
            self.assertEqual(ws.recv(TIMEOUT), "once")
            with self.assertRaises(ConnectionClosedOK) as closed:
                ws.recv(TIMEOUT)
            self.assertEqual(closed.exception.rcvd.code, 1000)
            self.assertEqual(closed.exception.rcvd.reason, "bye")

    def test_subprotocol(self):
        with connect(self.server.url(), subprotocols=["chat", "echo"]) as ws:
            self.assertEqual(ws.subprotocol, "echo")
        with connect(self.server.url(), subprotocols=["chat"]) as ws:
            self.assertIsNone(ws.subprotocol)

    def test_wrong_version(self):
        response = raw_request(self.server.port, upgrade_request(version="12"))
        self.assertTrue(response.startswith(b"HTTP/1.1 426"), response)
        self.assertIn(b"\r\nsec-websocket-version: 13\r\n", response.lower())

    def test_bad_key(self):
        response = raw_request(self.server.port, upgrade_request(key="c2hvcnQ="))
        self.assertTrue(response.startswith(b"HTTP/1.1 400"), response)

    def test_client_sees_wrong_version_refused(self):
        with self.assertRaises(InvalidStatus) as refused:
            connect(self.server.url(), additional_headers={"Sec-WebSocket-Version": "8"})
        self.assertEqual(refused.exception.response.status_code, 426)

    def test_pipelined_frames(self):
        frames = masked_frame(0x1, b"first") + masked_frame(0x2, b"second")
        expected = b"\x81\x05first\x82\x06second"
        response = raw_request(
            self.server.port, upgrade_request(), frames,
            done=lambda data: data.partition(b"\r\n\r\n")[2].startswith(expected),
        )
        head, _, body = response.partition(b"\r\n\r\n")
        self.assertTrue(head.startswith(b"HTTP/1.1 101"), response)
        self.assertEqual(body[:7], b"\x81\x05first")
        self.assertEqual(body[7:15], b"\x82\x06second")

    def test_shutdown_closes_sessions(self):
        ws = connect(self.server.url())
        ws.send("still here")
        self.assertEqual(ws.recv(TIMEOUT), "still here")
        self.assertEqual(self.server.shutdown(), 0)
        with self.assertRaises(ConnectionClosedOK) as closed:
            ws.recv(TIMEOUT)
        self.assertEqual(closed.exception.rcvd.code, 1001)


if __name__ == "__main__":
    unittest.main()
