import FlatV.Retire
import FlatV.DigestProof

/-! The verifier call of a successful retirement as a proof witness: the state
and memory at `_verify`, the issuer's key in that memory and what `_verify`
established for the digest at index zero. This introduces no on-chain receipt,
event or extra call. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

variable {s : Sevm} {b d : Devm}

/-- `row` is the state `_verify` starts from (equal to the pre-state), `memory`
its memory, `ptr` the issuer's key: the six words at `ptr` are the profile ID,
material, scope, start, height and rights of `rowAt(signer)`. -/
structure Invocation (s : Sevm) (b : Devm) where
  row : Devm
  memory : Mem
  ptr : Nat
  same : row.state = b.state
  key : ∃ x f, RowAt memory 128 f x ptr (rowView s b (cdw s 4))
  verified : Verified s row memory ptr (retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s)) 0

theorem invocation (h : Checks s b d) : Nonempty (Invocation s b) := by
  obtain ⟨row,memory,ptr,same,key,verified⟩ := h.proof
  exact ⟨⟨row,memory,ptr,same,key,verified⟩⟩

/-- Canonical verify(address,bytes32,bytes32,bytes32,uint64,uint8,bytes).
Management uses a reusable key, index zero and height zero. -/
def adapterInput (p : Profile) (material digest : Nat) (sig : Bytes) :=
  toU8 (be 4 0x4cb63b89 ++ be 32 p.dependency ++ be 32 p.parameters ++ be 32 material ++
    be 32 digest ++ be 32 0 ++ be 32 0 ++ be 32 224 ++ be 32 sig.length) ++ sig ++
    List.replicate ((32 - sig.length % 32) % 32) (0 : UInt8)

/-- The stored profile of a credential's verifier ID. -/
def keyProfile (s : Sevm) (b : Devm) (c : Codec) (k : Credential) :=
  profileOf c (words s b) (Agile.ident (scheme k.key))

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.invocation
