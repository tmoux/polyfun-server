module

public import PolyFunServer.Auth.Compile

/-!
# Client-side token middleware and the auth bridge

The client side of session-token state removal is a `StatefulMiddleware` holding `Option Tok`.
It encodes each protocol request, sends it over `AuthWire`, updates its stored token with
`newToken` when present (keeping the old token otherwise), and decodes the response. Bundled
with `compile`, it forms `authBridge`.

## Main definitions

* `ProtocolClientError`: errors visible to a client talking to the compiled stateless server.
* `compileClient`: stateful client middleware implementing `P` (with `ProtocolClientError`) over
  `AuthWire`.
* `authBridge`: the `Bridge` pairing `compile` and `compileClient`.
-/

@[expose] public section

universe uA

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core

/-- Errors returned to a client running a session through `compileClient`. -/
inductive ProtocolClientError (TokErr DErr : Type) where
  /-- The stateless server rejected the request. -/
  | auth (e : AuthError TokErr DErr)
  /-- The server accepted the request, but its response body failed to decode. -/
  | badResponse (e : DErr)
  deriving DecidableEq, Repr

/-- The stateful client middleware for `authBridge`: keeps the latest session token,
encodes requests, calls the stateless wire API, keeps `newToken.or tok`, and decodes
responses. -/
@[simps]
def compileClient {S : Type} (P : Protocol.{0, uA, 0} S) {Wire WireResp Tok TokErr DErr : Type}
    (codec : ProtocolCodec P Wire WireResp DErr) :
    StatefulMiddleware
      (P.toIPFunctor.sigmaPFunctor.withExcept (ProtocolClientError TokErr DErr))
      (AuthWire Tok Wire WireResp TokErr DErr)
      (Option Tok) where
  toFun req := StateT.mk fun tok ↦
    FreeM.liftBind (P := AuthWire Tok Wire WireResp TokErr DErr)
      ⟨tok, codec.encodeReq req.1 req.2⟩ fun
      | .error e => FreeM.pure (.error (.auth e), tok)
      | .ok acc =>
        FreeM.pure ((codec.decodeResp req.1 req.2 acc.body).mapError .badResponse,
          acc.newToken.or tok)

/-- The server/client bridge compiling a stateful session protocol `P` onto the stateless
wire API `AuthWire` and back. -/
def authBridge {S Id Time Tok Wire WireResp TokErr DErr : Type}
    [LE Time] [DecidableLE Time] {P : Protocol.{0, uA, 0} S}
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    Bridge
      (P.toIPFunctor.sigmaPFunctor.withExcept (ProtocolClientError TokErr DErr))
      (AuthWire Tok Wire WireResp TokErr DErr)
      (AuthServerE P Id Time Tok TokErr)
      (Option Tok) where
  server := compile cfg codec
  client := compileClient P codec

end PolyFunServer.Auth
