module

public import Updraft.Server
public import Updraft.Upgrade

/-!
# Updraft

An HTTP/1.1 server that serves requests and protocol upgrades, such as WebSocket, on one port. It
drives the stdlib's HTTP/1.1 machine (`Std.Http.Protocol.H1`) with a fork of the stdlib's
connection loop that can hand the connection over after a `101 Switching Protocols` response.

The library depends on no other part of levitate, so it can move to a repository of its own.
-/
