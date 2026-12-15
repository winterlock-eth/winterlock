import FlatV.BundleOwner

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {w : Session} {bs : Bytes} {xs : List Part} {caller threshold observed : Nat}

/-- The two getters see the threshold loaded for checkNSignatures and
the incremented transaction nonce. This is a separate Safe premise. -/
structure Getters (w : Session) (threshold observed : Nat) : Prop where
  thresholdEq : threshold = w.threshold
  nonceEq : observed = w.tx.nonce+1
  noWrap : observed < 2^256

/-- Safe's contract-only projection is derived from guard parsing.
The resulting votes pass the existing Safe model with the owner's base
approval predicate, and individually carry the guard evidence result. -/
theorem votes (safe : Accepted w bs) (hook : Hook w bs caller threshold observed xs)
    (getters : Getters w threshold observed)
    (unchanged : ∀ x ∈ xs, Stable w (w.observe x.owner)) :
    safeParts bs (65*w.threshold) w.threshold 0 = some xs ∧
    packed bs.length (65*w.threshold) xs ∧ xs.length = w.threshold ∧
    Safe.check (rules w) w.tx (xs.map (vote w)) = true ∧
    (xs.map Part.owner).Nodup ∧ ∀ x ∈ xs, Counted w x (w.observe x.owner) := by
  obtain ⟨rfl,rfl,_⟩ := getters
  obtain ⟨parts,size,contiguous⟩ := same_parts le_rfl hook.parts
  obtain ⟨sorted,owners⟩ := safe.checked _ parts
  have allVotes : ∀ x ∈ xs, Counted w x (w.observe x.owner) := by
    intro x hx
    exact counted (owners x hx).2 (unchanged x hx) (hook.counted x hx)
  refine ⟨parts,contiguous,size,?_,sorted.imp (fun lt => Nat.ne_of_lt lt),allVotes⟩
  have len : (xs.map (vote w)).length = w.threshold := by rw [List.length_map,size]
  have take : (xs.map (vote w)).take (rules w).threshold = xs.map (vote w) :=
    List.take_of_length_le len.le
  unfold Safe.check
  simp only [take,List.map_map]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨rfl,safe.positive,len,sorted⟩,List.all_eq_true.mpr ?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact Bool.and_eq_true_iff.mpr ⟨(owners x hx).1,(allVotes x hx).valid⟩

end Blanc.Lift.FlatSafeOwner.Bundle
