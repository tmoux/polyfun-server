module

/-!
# Structured decode errors

Defines `PolyFunServer.Schema.DecodeError`, returned when decoding URL segments,
query parameters, headers, JSON payloads, binary frames, or refined domain values.
-/

@[expose] public section

namespace PolyFunServer.Schema

/-- Structured error produced when decoding URL segments, query parameters,
headers, JSON payloads, binary frames, or refined domain values. -/
inductive DecodeError : Type where
  /-- Failed to parse raw text or bytes as the expected format. -/
  | parse (expected : String) (raw : String)
  /-- Required record field was absent from a JSON object. -/
  | missingField (field : String)
  /-- Tagged union discriminator did not match any declared variant. -/
  | unknownTag (tag : String)
  /-- Wire value decoded structurally but failed a domain refinement predicate. -/
  | invalidValue (msg : String)
  deriving DecidableEq, Repr

end PolyFunServer.Schema
