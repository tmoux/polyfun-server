module

/-!
# Low-level OpenSSL memory-BIO TLS FFI bindings

Opaque `ExternalClass`-managed handles (`TlsServerCtx`, `TlsClientCtx`, `TlsEngine`) backed by
`c/polyfun_tls.c`. The C layer performs zero socket I/O, driving OpenSSL purely over in-memory
`BIO_s_mem` pairs so Lean's asynchronous transports handle all networking, timeouts, and shutdown.
-/

public section

namespace PolyFunServer.Tls

/-- Opaque OpenSSL server `SSL_CTX` handle loaded with certificate chain and private key. -/
private opaque TlsServerCtxPointed : NonemptyType

/-- Opaque OpenSSL server TLS context. -/
def TlsServerCtx : Type := TlsServerCtxPointed.type

instance : Nonempty TlsServerCtx := TlsServerCtxPointed.property

/-- Opaque reusable OpenSSL client `SSL_CTX` handle holding trust-store verification state. -/
private opaque TlsClientCtxPointed : NonemptyType

/-- Opaque OpenSSL client TLS context. -/
def TlsClientCtx : Type := TlsClientCtxPointed.type

instance : Nonempty TlsClientCtx := TlsClientCtxPointed.property

/-- Opaque in-memory OpenSSL TLS state machine (`SSL*` + `BIO_s_mem` pair). -/
private opaque TlsEnginePointed : NonemptyType

/-- Opaque memory-BIO TLS engine. -/
def TlsEngine : Type := TlsEnginePointed.type

instance : Nonempty TlsEngine := TlsEnginePointed.property

/-- Create a hardened OpenSSL server context (TLS 1.2+) from PEM certificate and key files. -/
@[extern "polyfun_tls_server_ctx_new"]
opaque TlsServerCtx.new (certPemPath keyPemPath : @& String) : IO TlsServerCtx

/-- Create a reusable hardened OpenSSL client context (TLS 1.2+) loading the CA bundle once. -/
@[extern "polyfun_tls_client_ctx_new"]
opaque TlsClientCtx.new (caCertPemPath : @& Option String) (insecureSkipVerify : Bool) :
    IO TlsClientCtx

/-- Allocate a server-mode memory-BIO `TlsEngine` from `ctx`. -/
@[extern "polyfun_tls_engine_new_server"]
opaque TlsEngine.newServer (ctx : @& TlsServerCtx) : IO TlsEngine

/-- Allocate a client-mode memory-BIO `TlsEngine` from `ctx` with SNI and hostname verification
(requiring a non-empty `serverName` whenever verification is enabled). -/
@[extern "polyfun_tls_engine_new_client"]
opaque TlsEngine.newClient (ctx : @& TlsClientCtx) (serverName : @& String) : IO TlsEngine

/-- Feed raw encrypted ciphertext received from the wire into the engine's read BIO. -/
@[extern "polyfun_tls_engine_feed"]
opaque TlsEngine.feed (engine : @& TlsEngine) (data : @& ByteArray) : IO Unit

/-- Notify the engine's read BIO that the underlying transport reached EOF so OpenSSL
distinguishes authenticated `close_notify` from unauthenticated truncation. -/
@[extern "polyfun_tls_engine_signal_eof"]
opaque TlsEngine.signalEof (engine : @& TlsEngine) : IO Unit

/-- Advance the TLS handshake by one non-blocking step, returning `(done, hasPendingOut)`. -/
@[extern "polyfun_tls_engine_handshake_step"]
opaque TlsEngine.handshakeStep (engine : @& TlsEngine) : IO (Bool × Bool)

/-- Attempt to decrypt up to `maxBytes` plaintext bytes from the engine, returning
`(status, plaintext, hasPendingOut)` where `status` is `0` (data), `1` (want more wire data),
or `2` (clean TLS close-notify / closed engine). -/
@[extern "polyfun_tls_engine_read"]
opaque TlsEngine.read (engine : @& TlsEngine) (maxBytes : UInt32) :
    IO (UInt8 × ByteArray × Bool)

/-- Encrypt plaintext `data` into the engine's write BIO without performing socket I/O. -/
@[extern "polyfun_tls_engine_write"]
opaque TlsEngine.write (engine : @& TlsEngine) (data : @& ByteArray) : IO Unit

/-- Drain all pending encrypted bytes from the engine's write BIO. Call only while holding the
channel's write lock so TLS record ordering on the underlying transport is preserved. -/
@[extern "polyfun_tls_engine_drain_out"]
opaque TlsEngine.drainOut (engine : @& TlsEngine) : IO ByteArray

/-- Queue a TLS `close_notify` alert in the engine's write BIO. Returns `true` if bidirectional
shutdown has already completed. -/
@[extern "polyfun_tls_engine_shutdown"]
opaque TlsEngine.shutdown (engine : @& TlsEngine) : IO Bool

/-- Mark `engine` closed and immediately free its OpenSSL `SSL*` and owned memory BIOs. -/
@[extern "polyfun_tls_engine_close"]
opaque TlsEngine.close (engine : @& TlsEngine) : IO Unit

end PolyFunServer.Tls
