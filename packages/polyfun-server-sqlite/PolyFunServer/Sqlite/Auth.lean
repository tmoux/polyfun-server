module

public import PolyFunServer.Sqlite.Store
public import PolyFunServer.Auth.Http.Mount

/-!
# Opt-in SQLite session-authentication adapter (`PolyFunServer.Sqlite.Auth`)

Constructs a `SessionAuth` backend directly from a `SqliteStore` without coupling the base
`PolyFunServer.Sqlite` umbrella module to HTTP or token-text codecs.
-/

@[expose] public section

namespace PolyFunServer.Sqlite.SqliteStore

open PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Seal PolyFunServer.Auth

/-- Turnkey HMAC `KeyRing` session backend backed by `store.tokenStore`, constructing the
`Sealer.hmacKeyRing` internally and pruning expired nullifiers on server startup. -/
def hmacAuth {S : Type} [HasSchema S] {svc : VerifiedService S}
    (store : SqliteStore) (authCfg : AuthConfig S Nat) (keyRing : KeyRing)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (bearer : BearerConfig := {})
    (tokCodec : TokenTextCodec KeyedToken := TokenTextCodec.keyedToken) :
    SessionAuth svc :=
  SessionAuth.hmacKeyRing authCfg keyRing store.tokenStore clock bearer tokCodec

/-- Turnkey HMAC `KeyRing` session-cookie backend backed by `store.tokenStore`, constructing the
`Sealer.hmacKeyRing` internally and pruning expired nullifiers on server startup. -/
def hmacCookieAuth {S : Type} [HasSchema S] {svc : VerifiedService S}
    (store : SqliteStore) (authCfg : AuthConfig S Nat) (keyRing : KeyRing)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (cookie : CookieConfig := {})
    (tokCodec : TokenTextCodec KeyedToken := TokenTextCodec.keyedToken) :
    SessionAuth svc :=
  SessionAuth.hmacKeyRingCookie authCfg keyRing store.tokenStore clock cookie tokCodec

end PolyFunServer.Sqlite.SqliteStore
