module

/-!
# Low-level OpenSSL TLS FFI bindings

Opaque `ExternalClass`-managed handles (`TlsServerCtx`, `TlsListener`, `TlsConn`) backed by
`c/polyfun_tls.c`. All handles free underlying OpenSSL contexts and file descriptors safely
on garbage collection and support idempotent explicit closing.
-/

public section

namespace PolyFunServer.Tls

/-- Opaque OpenSSL server `SSL_CTX` handle loaded with certificate chain and private key. -/
opaque TlsServerCtxPointed : NonemptyType
/-- Opaque OpenSSL server TLS context. -/
def TlsServerCtx : Type := TlsServerCtxPointed.type

instance : Nonempty TlsServerCtx := TlsServerCtxPointed.property

/-- Opaque listening TCP socket handle for TLS server accept loops. -/
opaque TlsListenerPointed : NonemptyType
/-- Opaque TLS listening socket. -/
def TlsListener : Type := TlsListenerPointed.type

instance : Nonempty TlsListener := TlsListenerPointed.property

/-- Opaque established TLS connection handle (`SSL*` + socket fd). -/
opaque TlsConnPointed : NonemptyType
/-- Opaque TLS connection. -/
def TlsConn : Type := TlsConnPointed.type

instance : Nonempty TlsConn := TlsConnPointed.property

/-- Create an OpenSSL server context (TLS 1.2+) from PEM certificate chain and private key. -/
@[extern "polyfun_tls_server_ctx_new"]
opaque tlsServerCtxNew (certPemPath keyPemPath : @& String) : IO TlsServerCtx

/-- Bind and listen on `host:port`, returning `(listener, actualPort)`. -/
@[extern "polyfun_tls_listener_bind"]
opaque tlsListenerBind (host : @& String) (port : UInt16) (backlog : UInt32) :
    IO (TlsListener × UInt16)

/-- Accept one TCP connection without blocking on the TLS handshake, returning `(conn, peerAddr)`.
Call `tlsConnHandshake` on a per-connection task before reading or writing. -/
@[extern "polyfun_tls_listener_accept"]
opaque tlsListenerAccept (listener : @& TlsListener) (ctx : @& TlsServerCtx)
    (ioTimeoutMs : UInt32) : IO (TlsConn × String)

/-- Complete the TLS handshake for a newly accepted (or connected) `TlsConn`. -/
@[extern "polyfun_tls_conn_handshake"]
opaque tlsConnHandshake (conn : @& TlsConn) : IO Unit

/-- Close the listening TLS socket (idempotent). -/
@[extern "polyfun_tls_listener_close"]
opaque tlsListenerClose (listener : @& TlsListener) : IO Unit

/-- Open a TCP connection and perform a client-side TLS handshake (TLS 1.2+) with SNI and
certificate/hostname verification enabled unless `insecureSkipVerify = true`. -/
@[extern "polyfun_tls_client_connect"]
opaque tlsClientConnect (host : @& String) (port : UInt16) (serverName : @& String)
    (caCertPath : @& Option String) (insecureSkipVerify : Bool) (timeoutMs : UInt32) :
    IO TlsConn

/-- Read up to `maxBytes` decrypted bytes from `conn`. Returns an empty `ByteArray` on EOF. -/
@[extern "polyfun_tls_read"]
opaque tlsRead (conn : @& TlsConn) (maxBytes : UInt32) : IO ByteArray

/-- Write all bytes in `data` to `conn` over TLS. -/
@[extern "polyfun_tls_write_all"]
opaque tlsWriteAll (conn : @& TlsConn) (data : @& ByteArray) : IO Unit

/-- Write every non-empty byte array in `chunks` sequentially over TLS. -/
def tlsWriteChunks (conn : TlsConn) (chunks : Array ByteArray) : IO Unit :=
  chunks.forM fun bs ↦ if bs.isEmpty then pure () else tlsWriteAll conn bs

/-- Shut down and close `conn` (idempotent). -/
@[extern "polyfun_tls_close"]
opaque tlsClose (conn : @& TlsConn) : IO Unit

end PolyFunServer.Tls
