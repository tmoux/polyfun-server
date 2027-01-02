import PolyFunServer.Biscuit.Token
import PolyFunServer.Auth.Effects

/-!
# Biscuit session-effect handlers (`PolyFunServer.Biscuit.Auth`)

Bridges `BiscuitToken` and proof-carrying `VerifiedBiscuit` witnesses into `PolyFunServer.Auth`
`IssueE` / `VerifyE` handlers for single-pass policy + claims verification across `Auth.compile`.
-/

namespace PolyFunServer.Biscuit

open PFunctor PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth
open _root_.Biscuit.Crypto

/-- Token carrier enabling single-pass Biscuit policy + claims verification across `Auth.compile`:
inbound verified requests carry `.verified`, while newly issued responses carry `.minted`. -/
inductive BiscuitSessionToken where
  /-- Inbound token already verified against request facts and Datalog authorizer policies. -/
  | verified (v : VerifiedBiscuit)
  /-- Newly minted outbound token returned in response headers. -/
  | minted (tok : BiscuitToken)
  deriving DecidableEq

/-- Extract the underlying wire `BiscuitToken`. -/
def BiscuitSessionToken.toBiscuitToken : BiscuitSessionToken → BiscuitToken
  | .verified v => v.token
  | .minted tok => tok

/-- Construct an `IO` `IssueE S Time BiscuitToken` handler using `BiscuitExtern.suite`. -/
@[simps]
def biscuitIssueHandler {S Id Time : Type}
    [WireCodec (TokenClaims S Id Time)]
    (kr : BiscuitKeyRing) (cfg : BiscuitConfig) (nextId : IO Id)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO (IssueE S Time BiscuitToken) where
  toFun q := do
    let claims : TokenClaims S Id Time := ⟨q.1, ← nextId, q.2⟩
    match ← mintBiscuit suite kr cfg (ByteCodec.binary (TokenClaims S Id Time)) claims with
    | .ok tok => pure tok
    | .error _ => throw (IO.userError "failed to mint Biscuit session token")

/-- Construct an `IO` `IssueE S Time BiscuitSessionToken` handler returning `.minted` tokens. -/
@[simps]
def biscuitSessionIssueHandler {S Id Time : Type}
    [WireCodec (TokenClaims S Id Time)]
    (kr : BiscuitKeyRing) (cfg : BiscuitConfig) (nextId : IO Id)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO (IssueE S Time BiscuitSessionToken) where
  toFun q := .minted <$> (biscuitIssueHandler kr cfg nextId suite q)

/-- Single-pass `VerifyE` handler decoding `VerifiedBiscuit` claims without re-verifying
signatures. Fails closed with `.missingClaims` on unverified `.minted` values or when
`v.claimsPredicate ≠ cfg.claimsPredicate`. Because `VerifiedBiscuit` does not bind the key ring
or authorizer policy, only pair this handler directly with `withBiscuitSession` and a matching
`biscuitVerifyHandler`. -/
@[simps]
def biscuitSessionVerifyHandler {S Id Time : Type}
    [WireCodec (TokenClaims S Id Time)]
    (cfg : BiscuitConfig) :
    Handler IO (VerifyE S Id Time BiscuitSessionToken (BiscuitError DecodeError)) where
  toFun
    | .verified v =>
      if v.claimsPredicate == cfg.claimsPredicate then
        pure (v.decodeClaims (ByteCodec.binaryBounded (TokenClaims S Id Time) cfg.binaryLimits))
      else
        pure (.error .missingClaims)
    | .minted _ => pure (.error .missingClaims)

end PolyFunServer.Biscuit
