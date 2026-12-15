import FlatV.BundleRead

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

def row (x : Part) := wordAt x.envelope 0
def lane (x : Part) := wordAt x.envelope 32
def nonce (x : Part) := wordAt x.envelope 352
def proofSize (x : Part) := wordAt x.envelope 384
def proof (x : Part) := (x.envelope.drop 416).take (proofSize x)
def evidence (x : Part) := x.envelope.drop (416+proofSize x)

/-- Only the transaction branch of SafeEnvelope.split reaches preview. -/
structure Split (x : Part) (n : Nat) : Prop where
  addressable : row x < 2^128
  transaction : lane x ≤ 1
  bound : proofSize x ≤ 32768
  fits : 416 + proofSize x ≤ x.envelope.length
  signed : nonce x = n

/-- Shared output of the hook parser. The concrete continuation relates
each vote to the frame in which the compiled guard inspected its code. -/
structure Parsed (bs : Bytes) (caller account threshold n pin : Nat)
    (xs : List Part) (reached : Part → Devm → Prop) : Prop where
  sender : caller = account
  noWrap : n + 1 < 2^256
  parts : guardParts bs threshold 0 (65*threshold) = some xs
  checked : ∀ x ∈ xs, Split x n ∧ ∃ before, reached x before ∧
    let image := before.getCode (Nat.toB256 x.owner).toAdr
    image.size ≠ 0 ∧ kec image.data.toList = pin

end Blanc.Lift.FlatSafeOwner.Bundle
