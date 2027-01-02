module

public import PolyFunServer.Sqlite.Store
public import PolyFunServer.Auth.Http.Service

/-!
# Opt-in SQLite session-authentication adapter (`PolyFunServer.Sqlite.Auth`)

Constructs a `SessionAuth` backend directly from a `SqliteStore` without coupling the base
`PolyFunServer.Sqlite` umbrella module to HTTP or token-text codecs.
-/

@[expose] public section

namespace PolyFunServer.Sqlite.SqliteStore

open PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Seal PolyFunServer.Auth

/-- Turnkey HMAC `HmacKeyRing` session backend backed by `store.nullifierStore`, constructing the
sealer internally and pruning expired nullifiers on server startup. -/
def hmacSessionAuth {S : Type} [WireCodec S] {svc : VerifiedServiceSpec S}
    (store : SqliteStore) (policy : TokenPolicy S Nat) (keyRing : HmacKeyRing)
    (mac : Sealer.MacBackend := .pureHmacSha256)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (bearer : BearerConfig := {}) :
    SessionAuth svc :=
  SessionAuth.hmac policy keyRing store.nullifierStore mac clock bearer

/-- Turnkey HMAC `HmacKeyRing` session-cookie backend backed by `store.nullifierStore`,
constructing the sealer internally and pruning expired nullifiers on server startup. -/
def hmacCookieSessionAuth {S : Type} [WireCodec S] {svc : VerifiedServiceSpec S}
    (store : SqliteStore) (policy : TokenPolicy S Nat) (keyRing : HmacKeyRing)
    (mac : Sealer.MacBackend := .pureHmacSha256)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (cookie : CookieConfig := {}) :
    SessionAuth svc :=
  SessionAuth.hmacCookie policy keyRing store.nullifierStore mac clock cookie

end PolyFunServer.Sqlite.SqliteStore
