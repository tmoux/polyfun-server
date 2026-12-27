module

public import PolyFunServerAuth.Compile

/-!
# Client-side token middleware and the auth adapter

The client side of session-token state removal is a `StatefulMiddleware` holding `Option Tok`.
It encodes each protocol request, sends it over `StatelessF`, updates its stored token with
`newToken` when present (keeping the old token otherwise), and decodes the response. Bundled
with `compile`, it forms `authAdapter`.

## Main definitions

* `RemoteError`: errors visible to a client talking to the compiled stateless server.
* `clientMiddleware`: stateful client middleware implementing `P` (with `RemoteError`) over
  `StatelessF`.
* `authAdapter`: the `Adapter` pairing `compile` and `clientMiddleware`.
-/

@[expose] public section

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core

/-- Errors returned to a client running a session through `clientMiddleware`. -/
inductive RemoteError (TokErr DErr : Type) where
  /-- The stateless server rejected the request. -/
  | auth (e : AuthError TokErr DErr)
  /-- The server accepted the request, but its response body failed to decode. -/
  | badResponse (e : DErr)
  deriving DecidableEq, Repr

/-- The stateful client middleware for `authAdapter`: keeps the latest session token,
encodes requests, calls the stateless wire API, keeps `newToken.or tok`, and decodes
responses. -/
@[simps]
def clientMiddleware {S : Type} (P : Protocol.{0, 0, 0} S) {Wire WireResp Tok TokErr DErr : Type}
    (codec : ProtocolCodec P Wire WireResp DErr) :
    StatefulMiddleware
      (P.toIPFunctor.sigmaPFunctor.withExcept (RemoteError TokErr DErr))
      (StatelessF Tok Wire WireResp TokErr DErr)
      (Option Tok) where
  toFun req := StateT.mk fun tok ↦
    FreeM.liftBind (P := StatelessF Tok Wire WireResp TokErr DErr)
      ⟨tok, codec.encodeReq req.1 req.2⟩ fun
      | .error e => FreeM.pure (.error (.auth e), tok)
      | .ok acc =>
        let tok' := acc.newToken.or tok
        match codec.decodeResp req.1 req.2 acc.body with
        | .error e => FreeM.pure (.error (.badResponse e), tok')
        | .ok resp => FreeM.pure (.ok resp, tok')

/-- The server/client adapter compiling a stateful session protocol `P` onto the stateless
wire API `StatelessF` and back. -/
def authAdapter {S Id Time Tok Wire WireResp TokErr DErr : Type}
    [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)]
    {P : Protocol.{0, 0, 0} S}
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    Adapter
      (P.toIPFunctor.sigmaPFunctor.withExcept (RemoteError TokErr DErr))
      (StatelessF Tok Wire WireResp TokErr DErr)
      (ServerInner P Id Time Tok TokErr)
      (Option Tok) where
  server := compile cfg codec
  client := clientMiddleware P codec

end PolyFunServer.Auth
