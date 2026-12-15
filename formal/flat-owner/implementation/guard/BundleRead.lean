import FlatV.GuardBytes

/-! The Safe projection follows each contract-signature offset separately.
The guard keeps its own cursor, consumes exactly the dynamic region and
requires canonical addresses. Both operations take the raw signature bytes. -/
namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 850000

structure Part where
  owner : Nat
  offset : Nat
  envelope : Bytes

def wordAt (bs : Bytes) (i : Nat) := Bytes.toNat (bs.sliceD i 32 0)

def payload (bs : Bytes) (i : Nat) := (bs.drop (i+32)).take (wordAt bs i)

/-- The v=0 projection of the two Safe checkNSignatures loops. A different
mode has no contract-only projection, even if Safe could accept it. -/
def safeParts (bs : Bytes) (fixed : Nat) : Nat → Nat → Option (List Part)
  | 0, _ => some []
  | n+1, i =>
    let off := wordAt bs (i+32)
    if i+65 ≤ bs.length ∧ bs[i+64]? = some 0 ∧ fixed ≤ off ∧
        off+32+wordAt bs off ≤ bs.length then
      (safeParts bs fixed n (i+65)).map fun tail =>
        ⟨wordAt bs i % 2^160,off,payload bs off⟩ :: tail
    else none

/-- The guard's stricter _check walk. All length arithmetic is in Nat
with explicit bounds, modeling successful checked additions and slices. -/
def guardParts (bs : Bytes) : Nat → Nat → Nat → Option (List Part)
  | 0, _, cursor => if cursor = bs.length then some [] else none
  | n+1, i, cursor =>
    if i+65 ≤ bs.length ∧ wordAt bs i < 2^160 ∧ bs[i+64]? = some 0 ∧
        wordAt bs (i+32) = cursor ∧ cursor+32+wordAt bs cursor ≤ bs.length then
      (guardParts bs n (i+65) (cursor+32+wordAt bs cursor)).map fun tail =>
        ⟨wordAt bs i,cursor,payload bs cursor⟩ :: tail
    else none

variable {bs : Bytes} {n i fixed cursor : Nat} {xs : List Part}

/-- No skipped or shared length words. The last envelope ends exactly
at the end of the signature blob, with no trailing bytes or padding. -/
def packed (endAt : Nat) : Nat → List Part → Prop
  | pos, [] => pos = endAt
  | pos, x :: tail => x.offset = pos ∧ packed endAt (pos+32+x.envelope.length) tail

theorem same_parts (start : fixed ≤ cursor)
    (ok : guardParts bs n i cursor = some xs) :
    safeParts bs fixed n i = some xs ∧ xs.length = n ∧ packed bs.length cursor xs := by
  induction n generalizing i cursor xs with
  | zero =>
    rw [guardParts] at ok
    split at ok
    · cases ok
      exact ⟨rfl,rfl,by rwa [packed]⟩
    contradiction
  | succ n ih =>
    rw [guardParts] at ok
    split at ok
    · rename_i h
      obtain ⟨fit,address,mode,off,bound⟩ := h
      obtain ⟨tail,sub,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨parts,size,contiguous⟩ := ih (by omega) sub
      rw [safeParts]
      rw [off,ite_eq_left ⟨fit,mode,start,bound⟩,parts,Option.map_some,Nat.mod_eq_of_lt address]
      have len : (payload bs cursor).length = wordAt bs cursor := by
        rw [payload,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
      exact ⟨rfl,by rw [List.length_cons,size],by rw [packed,len]; exact ⟨rfl,contiguous⟩⟩
    contradiction

theorem wrong_offset (bad : wordAt bs (i+32) ≠ cursor) :
    guardParts bs (n+1) i cursor = none := by simp [guardParts,bad]

theorem unsupported (bad : bs[i+64]? ≠ some 0) :
    guardParts bs (n+1) i cursor = none := by simp [guardParts,bad]

theorem noncanonical (bad : 2^160 ≤ wordAt bs i) :
    guardParts bs (n+1) i cursor = none := by
  rw [guardParts,ite_eq_right (fun h => (Nat.not_lt_of_ge bad) h.2.1)]

theorem trailing (extra : cursor < bs.length) :
    guardParts bs 0 i cursor = none := by simp [guardParts,Nat.ne_of_lt extra]

end Blanc.Lift.FlatSafeOwner.Bundle
