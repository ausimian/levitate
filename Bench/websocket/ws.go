package main

import (
	"bufio"
	"bytes"
	"crypto/rand"
	"crypto/sha1"
	"crypto/subtle"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"time"
)

// Just enough of RFC 6455 to load an echo server, and to be one: whole messages and the closing
// handshake, with no fragments, pings or extensions.

const (
	opText   = 0x1
	opBinary = 0x2
	opClose  = 0x8

	maxHeader = 10 // Without a masking key.
)

func acceptKey(key string) string {
	sum := sha1.Sum([]byte(key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"))
	return base64.StdEncoding.EncodeToString(sum[:])
}

// appendHeader appends the header of an unfragmented frame, without a masking key.
func appendHeader(b []byte, opcode byte, length int, masked bool) []byte {
	var mask byte
	if masked {
		mask = 0x80
	}
	b = append(b, 0x80|opcode)
	switch {
	case length < 126:
		return append(b, mask|byte(length))
	case length < 1<<16:
		return binary.BigEndian.AppendUint16(append(b, mask|126), uint16(length))
	default:
		return binary.BigEndian.AppendUint64(append(b, mask|127), uint64(length))
	}
}

// readHeader reads the header of an unfragmented frame, up to any masking key.
func readHeader(r *bufio.Reader) (opcode byte, masked bool, length int, err error) {
	var b [8]byte
	if _, err = io.ReadFull(r, b[:2]); err != nil {
		return
	}
	if b[0]&0xF0 != 0x80 {
		return 0, false, 0, fmt.Errorf("unexpected first byte %#x of a frame", b[0])
	}
	opcode, masked, length = b[0]&0xF, b[1]&0x80 != 0, int(b[1]&0x7F)
	switch length {
	case 126:
		_, err = io.ReadFull(r, b[:2])
		length = int(binary.BigEndian.Uint16(b[:2]))
	case 127:
		_, err = io.ReadFull(r, b[:8])
		length = int(binary.BigEndian.Uint64(b[:8]))
	}
	return
}

// xorMask masks or unmasks payload in place.
func xorMask(key [4]byte, payload []byte) {
	var block [4096]byte
	n := min(len(payload), len(block))
	for i := 0; i < n; i++ {
		block[i] = key[i%4]
	}
	for len(payload) > 0 {
		done := subtle.XORBytes(payload, payload, block[:])
		payload = payload[done:]
	}
}

// maskedFrame is a client's frame, under a random key.
func maskedFrame(opcode byte, payload []byte) []byte {
	var key [4]byte
	rand.Read(key[:])
	b := appendHeader(make([]byte, 0, maxHeader+4+len(payload)), opcode, len(payload), true)
	b = append(append(b, key[:]...), payload...)
	xorMask(key, b[len(b)-len(payload):])
	return b
}

// client is one WebSocket connection, which sends the same message over and over.
type client struct {
	conn    net.Conn
	r       *bufio.Reader
	opcode  byte
	payload []byte // What each echo must be. Random, so another client's echo does not match.
	frame   []byte // The message as sent. Built once, so that masking costs nothing while timing.
	echo    []byte
}

func dial(addr string, opcode byte, size int) (*client, error) {
	conn, err := net.DialTimeout("tcp", addr, handshakeTimeout)
	if err != nil {
		return nil, err
	}
	conn.SetDeadline(time.Now().Add(handshakeTimeout))
	c := &client{conn: conn, r: bufio.NewReader(conn), opcode: opcode, echo: make([]byte, size)}
	if err := c.handshake(addr); err != nil {
		conn.Close()
		return nil, fmt.Errorf("handshake: %w", err)
	}
	c.payload = make([]byte, size)
	rand.Read(c.payload)
	if opcode == opText {
		// Hex digits, so that it is UTF-8.
		c.payload = []byte(hex.EncodeToString(c.payload))[:size]
	}
	c.frame = maskedFrame(opcode, c.payload)
	return c, nil
}

func (c *client) handshake(addr string) error {
	var nonce [16]byte
	rand.Read(nonce[:])
	key := base64.StdEncoding.EncodeToString(nonce[:])
	if _, err := fmt.Fprintf(c.conn, "GET / HTTP/1.1\r\nHost: %s\r\nUpgrade: websocket\r\n"+
		"Connection: Upgrade\r\nSec-WebSocket-Key: %s\r\nSec-WebSocket-Version: 13\r\n\r\n",
		addr, key); err != nil {
		return err
	}
	res, err := http.ReadResponse(c.r, nil)
	if err != nil {
		return err
	}
	if res.StatusCode != http.StatusSwitchingProtocols {
		return fmt.Errorf("the server answered %s", res.Status)
	}
	if got := res.Header.Get("Sec-WebSocket-Accept"); got != acceptKey(key) {
		return fmt.Errorf("wrong Sec-WebSocket-Accept %q", got)
	}
	return nil
}

// roundTrip sends the message and checks its echo.
func (c *client) roundTrip() error {
	if _, err := c.conn.Write(c.frame); err != nil {
		return err
	}
	opcode, masked, length, err := readHeader(c.r)
	if err != nil {
		return err
	}
	if opcode != c.opcode || masked || length != len(c.payload) {
		return fmt.Errorf("wrong echo: opcode %d, masked %t, %d bytes", opcode, masked, length)
	}
	if _, err := io.ReadFull(c.r, c.echo); err != nil {
		return err
	}
	if !bytes.Equal(c.echo, c.payload) {
		return errors.New("wrong echo: the payload differs")
	}
	return nil
}

// close runs the closing handshake, and waits for the server to close the connection.
func (c *client) close() error {
	defer c.conn.Close()
	if _, err := c.conn.Write(maskedFrame(opClose, []byte{0x03, 0xE8})); err != nil {
		return err
	}
	opcode, _, length, err := readHeader(c.r)
	if err != nil {
		return err
	}
	if opcode != opClose {
		return fmt.Errorf("opcode %d in answer to a close frame", opcode)
	}
	if n, err := io.Copy(io.Discard, c.r); err != nil {
		return err
	} else if n != int64(length) {
		return errors.New("bytes after the close frame")
	}
	return nil
}

// serveEcho is the reference server: it behaves as websocket-echo does, at a cost close to that of
// the system calls alone. What it reaches is roughly the most the load generator can measure.
func serveEcho() error {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return err
	}
	fmt.Printf("listening on %d\n", l.Addr().(*net.TCPAddr).Port)
	go func() {
		for {
			conn, err := l.Accept()
			if err != nil {
				fmt.Fprintln(os.Stderr, "accept:", err)
				os.Exit(1)
			}
			go func() {
				defer conn.Close()
				if err := echoAll(conn); err != nil {
					fmt.Fprintln(os.Stderr, "echo:", err)
				}
			}()
		}
	}()
	_, err = io.Copy(io.Discard, os.Stdin)
	return err
}

func echoAll(conn net.Conn) error {
	r := bufio.NewReader(conn)
	req, err := http.ReadRequest(r)
	if err != nil {
		return err
	}
	if _, err := fmt.Fprintf(conn, "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n"+
		"Connection: Upgrade\r\nSec-WebSocket-Accept: %s\r\n\r\n",
		acceptKey(req.Header.Get("Sec-WebSocket-Key"))); err != nil {
		return err
	}
	var buf []byte
	for {
		opcode, masked, length, err := readHeader(r)
		if err != nil {
			return err
		}
		if !masked {
			return errors.New("a client frame is not masked")
		}
		var key [4]byte
		if _, err := io.ReadFull(r, key[:]); err != nil {
			return err
		}
		if cap(buf) < maxHeader+length {
			buf = make([]byte, maxHeader+length)
		}
		// The header goes right before the payload, so that one write sends both.
		payload := buf[maxHeader : maxHeader+length]
		if _, err := io.ReadFull(r, payload); err != nil {
			return err
		}
		xorMask(key, payload)
		header := appendHeader(make([]byte, 0, maxHeader), opcode, length, false)
		start := maxHeader - len(header)
		copy(buf[start:], header)
		if _, err := conn.Write(buf[start : maxHeader+length]); err != nil {
			return err
		}
		if opcode == opClose {
			return nil
		}
	}
}
