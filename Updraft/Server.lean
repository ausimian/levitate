/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
-- FORK: forked from `src/lean/Std/Http/Server.lean` of Lean v4.37.1. Changes from upstream are
-- marked `FORK:`, so the fork can be rebased onto a later release.
module

-- FORK: imports the public stdlib modules instead of being part of the stdlib's prelude, and this
-- library's own connection driver.
public import Std.Async
public import Std.Async.TCP
public import Std.Sync.CancellationToken
public import Std.Sync.Semaphore
public import Std.Http.Server.Config
public import Std.Http.Server.Handler
public import Updraft.Server.Connection

public section

/-!
# HTTP Server

This module defines a simple, asynchronous HTTP/1.1 server implementation.

It provides the `Std.Http.Server` structure, which encapsulates all server state, and functions for
starting, managing, and gracefully shutting down the server.

The server runs entirely using `Async` and uses a shared `CancellationContext` to signal shutdowns.
Each active client connection is tracked, and the server automatically signals its shutdown
once all connections have closed.
-/

-- FORK: a namespace of its own, reusing the stdlib's `Handler`, `Config` and `RemoteAddr`.
namespace Updraft
open Std Std.Http Std.Async TCP
open Std.Http.Server (Handler)

set_option linter.all true

/--
The `Server` structure holds all state required to manage the lifecycle of an HTTP server, including
connection tracking and shutdown coordination.
-/
structure Server where

  /--
  The context used for shutting down all connections and the server.
  -/
  context : Std.CancellationContext

  /--
  Active HTTP connections
  -/
  activeConnections : Std.Mutex Nat

  /--
  Semaphore used to enforce the maximum number of simultaneous active connections.
  `none` means no connection limit.
  -/
  connectionLimit : Option Std.Semaphore

  /--
  Cancelled once the server has shut down, which every waiter observes. Its selector, unlike a
  task, can withdraw the waiter of a select that another case won.
  -/
  private shutdownDone : Std.CancellationToken

  /--
  Configuration of the server
  -/
  config : Std.Http.Config

  /--
  The local socket address the server is bound to. When `serve` is called with a port of `0`, this
  reflects the ephemeral port assigned by the OS rather than the requested address.
  `none` for servers constructed without an associated listening socket (e.g. `serveConnection`).
  -/
  localAddr : Option Net.SocketAddress := none

namespace Server

/--
Create a new `Server` structure with an optional configuration.
-/
def new (config : Std.Http.Config := {}) (localAddr : Option Net.SocketAddress := none) :
    IO Server := do
  let context ← Std.CancellationContext.new
  let activeConnections ← Std.Mutex.new 0
  let connectionLimit ←
    if config.maxConnections = 0 then
      pure none
    else
      some <$> Std.Semaphore.new config.maxConnections
  let shutdownDone ← Std.CancellationToken.new

  return { context, activeConnections, connectionLimit, shutdownDone, config, localAddr }

/--
Triggers cancellation of all requests and the accept loop in the server. This function should be used
in conjunction with `waitShutdown` to properly coordinate the shutdown sequence.
-/
@[inline]
def shutdown (s : Server) : Async Unit :=
  s.context.cancel .shutdown

/--
Waits for the server to shut down. Blocks until another task or async operation calls the `shutdown`
function and every connection has ended. Any number of tasks may wait, before or after the shutdown.
-/
@[inline]
def waitShutdown (s : Server) : Async Unit := do
  await (← s.shutdownDone.wait)

/--
Returns a `Selector` that waits for the server to shut down.
-/
@[inline]
def waitShutdownSelector (s : Server) : Selector Unit :=
  s.shutdownDone.selector

/--
Triggers cancellation of all requests and the accept loop, then waits for the server to fully shut down.
This is a convenience function combining `shutdown` and then `waitShutdown`.
-/
@[inline]
def shutdownAndWait (s : Server) : Async Unit := do
  s.context.cancel .shutdown
  s.waitShutdown

-- FORK: `frameCancellation`'s increment and decrement, split out so that the accept loop can
-- count a connection before its task exists.
private def enterFrame (s : Server) : BaseIO Unit :=
  s.activeConnections.atomically (modify (· + 1))

private def leaveFrame (s : Server) (releaseConnectionPermit : Bool) : BaseIO Unit := do
  if releaseConnectionPermit then
    if let some limit := s.connectionLimit then
      limit.release

  s.activeConnections.atomically do
    modify (· - 1)

    if (← get) = 0 ∧ (← s.context.isCancelled) then
      s.shutdownDone.cancel .shutdown

/-- FORK: with `counted`, the caller has already called `enterFrame`. -/
@[inline]
private def frameCancellation (s : Server) (releaseConnectionPermit : Bool := false)
    (counted : Bool := false) (action : ContextAsync α) : ContextAsync α := do
  if !counted then
    enterFrame s
  try
    action
  finally
    leaveFrame s releaseConnectionPermit

/--
Start a new HTTP/1.1 server on the given socket address. This function uses `Async` to handle tasks
and TCP connections, and returns a `Server` structure that can be used to cancel the server.
-/
def serve {σ : Type} [Handler σ]
    (addr : Net.SocketAddress)
    (handler : σ)
    (config : Config := {}) (backlog : UInt32 := 1024) : Async Server := do

  let server ← Socket.Server.mk
  server.bind addr
  server.listen backlog
  server.noDelay
  let localAddr ← server.getSockName

  let httpServer ← Server.new config (some localAddr)

  let runServer := do
    frameCancellation httpServer (action := do
      while true do
        let permitAcquired ←
          if let some limit := httpServer.connectionLimit then
            let permit ← limit.acquire
            await permit
            pure true
          else
            pure false

        let result ← Selectable.one #[
          .case (server.acceptSelector) (fun x => pure <| some x),
          .case (← ContextAsync.doneSelector) (fun _ => pure none)
        ]

        match result with
        | some client =>
          -- FORK: count the connection before its task exists. Counted only once the task
          -- starts, the loop could end the server between accepting it and the task starting,
          -- and `waitShutdown` would return while the connection is still served.
          enterFrame httpServer
          try
            let extensions ← do
              match (← EIO.toBaseIO client.getPeerName) with
              | .ok addr => pure <| Extensions.empty.insert (Std.Http.Server.RemoteAddr.mk addr)
              | .error _ => pure Extensions.empty

            ContextAsync.background
              (frameCancellation httpServer (releaseConnectionPermit := permitAcquired)
                (counted := true) (action := do
                  serveConnection client handler config extensions))
          catch e =>
            -- FORK: no task will serve the connection, so release what it holds.
            discard <| EIO.toBaseIO client.close
            leaveFrame httpServer permitAcquired
            throw e
        | none =>
          if permitAcquired then
            if let some limit := httpServer.connectionLimit then
              limit.release
          break
    )

  background (runServer httpServer.context)

  return httpServer

end Updraft.Server
