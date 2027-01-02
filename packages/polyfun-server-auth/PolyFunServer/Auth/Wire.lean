module

public import PolyFunServer.Auth.Effects

/-!
# The wire API of a stateless server

A compiled server exposes a single stateless operation: a request body together with the
client's current token (if any), answered with a response body and possibly a fresh token, or
with an authentication error. A `ProtocolCodec` says how the requests and responses of a
session protocol are carried in request and response bodies; since requests are decoded at the
state recorded in the token, decoding is state-dependent.

## Main definitions

* `TokenEnvelope`, `TokenReply`, `AuthError`, `AuthWire`.
* `ProtocolCodec P Wire WireResp DErr` and `ProtocolCodec.Lawful`.
* `ProtocolCodec.json P`: the codec given by `WireCodec` instances for every request and
  response type; lawful whenever the schemas are.
-/

@[expose] public section

universe uA

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core PolyFunServer.Schema

/-- A request on the wire: the client's current token, if any, and the encoded request. -/
structure TokenEnvelope (Tok Wire : Type) where
  /-- The token presented with the request; `none` starts a fresh session. -/
  token : Option Tok
  /-- The encoded request. -/
  body : Wire

/-- A successful answer on the wire. -/
structure TokenReply (Tok WireResp : Type) where
  /-- The encoded response. -/
  body : WireResp
  /-- The token for the next protocol state, when the transition mints one. -/
  newToken : Option Tok

/-- Why the stateless server rejected a request. -/
inductive AuthError (TokErr DErr : Type) where
  /-- The token did not verify. -/
  | badToken (e : TokErr)
  /-- The token verified but has expired. -/
  | expired
  /-- The body is not a valid request at the token's protocol state. -/
  | requestError (e : DErr)
  /-- The request consumes the token, and the token was already consumed. -/
  | replayed
  deriving DecidableEq, Repr

/-- The single stateless operation of a compiled server. -/
abbrev AuthWire (Tok Wire WireResp TokErr DErr : Type) : PFunctor.{0, 0} where
  A := TokenEnvelope Tok Wire
  B _ := Except (AuthError TokErr DErr) (TokenReply Tok WireResp)

/-- How the requests and responses of `P` are carried on the wire. Requests are decoded at a
given protocol state, responses for a given request. -/
structure ProtocolCodec {S : Type} (P : Protocol.{0, uA, 0} S) (Wire WireResp DErr : Type) where
  /-- Encode a request made at state `s`. -/
  encodeReq : (s : S) → P.Req s → Wire
  /-- Decode a request at state `s`. -/
  decodeReq : (s : S) → Wire → Except DErr (P.Req s)
  /-- Encode the response to request `r` at state `s`. -/
  encodeResp : (s : S) → (r : P.Req s) → P.Resp s r → WireResp
  /-- Decode the response to request `r` at state `s`. -/
  decodeResp : (s : S) → (r : P.Req s) → WireResp → Except DErr (P.Resp s r)

namespace ProtocolCodec

variable {S : Type} {P : Protocol.{0, uA, 0} S} {Wire WireResp DErr : Type}

/-- Decoding inverts encoding, for requests and for responses. -/
class Lawful (codec : ProtocolCodec P Wire WireResp DErr) : Prop where
  /-- Decoding an encoded request recovers it. -/
  decodeReq_encodeReq : ∀ s r, codec.decodeReq s (codec.encodeReq s r) = .ok r
  /-- Decoding an encoded response recovers it. -/
  decodeResp_encodeResp : ∀ s r b, codec.decodeResp s r (codec.encodeResp s r b) = .ok b

attribute [simp] Lawful.decodeReq_encodeReq Lawful.decodeResp_encodeResp

/-- JSON bodies through the `WireCodec` instance of every request and response type. -/
def json (P : Protocol.{0, 0, 0} S) [∀ s, WireCodec (P.Req s)]
    [∀ s r, WireCodec (P.Resp s r)] : ProtocolCodec P Lean.Json Lean.Json DecodeError where
  encodeReq _ r := WireCodec.encodeJson r
  decodeReq _ j := WireCodec.decodeJson j
  encodeResp _ _ b := WireCodec.encodeJson b
  decodeResp _ _ j := WireCodec.decodeJson j

instance (P : Protocol.{0, 0, 0} S) [∀ s, WireCodec (P.Req s)] [∀ s, LawfulWireCodec (P.Req s)]
    [∀ s r, WireCodec (P.Resp s r)] [∀ s r, LawfulWireCodec (P.Resp s r)] :
    (json P).Lawful where
  decodeReq_encodeReq _ r := LawfulWireCodec.decodeJson_encodeJson r
  decodeResp_encodeResp _ _ b := LawfulWireCodec.decodeJson_encodeJson b

end ProtocolCodec

end PolyFunServer.Auth
