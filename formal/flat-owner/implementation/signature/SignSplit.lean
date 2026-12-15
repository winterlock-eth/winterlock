import FlatV.SignHeader
import FlatV.SignSlice

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem diff {a b : Nat} (lo : b ≤ a) (hi : a < 2^256) :
    Nat.toB256 a - Nat.toB256 b = Nat.toB256 (a-b) := by
  onorm
  rw [← toB256_mod]
  congr 1
  omega

private theorem proofSlice {u v w x : B256}
    (hs : size s < 2^64) (bound : proofLen s ≤ 32768)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (proofLen s) :: Nat.toB256 (start s) ::
      u :: v :: w :: x :: Nat.toB256 (kind s) :: Nat.toB256 (row s) ::
      Nat.toB256 (size s) :: Nat.toB256 (pos s) :: tag :: S) M G) t_24f5_c43 (.done (.returned d))) :
    ∃ gas evidenceLen evidencePtr, d = St b (evidenceLen :: evidencePtr ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 (kind s) :: Nat.toB256 (row s) :: S) M gas ∧ start s + proofLen s ≤ size s := by
  have limits := start_bounds s
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 112) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 110) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,_,enough⟩ := cutSlice a
  have fits : start s + proofLen s ≤ size s := by
    onorm at enough
    omega
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 112) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 110) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [diff (Nat.le_add_right _ _) (by omega),Nat.add_sub_cancel_left]
  onorm
  exact ⟨_,_,_,rfl,fits⟩

private theorem splitProof {u v w x : B256}
    (hp : pos s < 2^65) (hs : size s < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (start s) :: Nat.toB256 0 ::
      u :: v :: w :: x :: Nat.toB256 (kind s) :: Nat.toB256 (row s) ::
      Nat.toB256 (size s) :: Nat.toB256 (pos s) :: tag :: S) M G) t_24bc_c43 (.done (.returned d))) :
    ∃ gas evidenceLen evidencePtr, d = St b (evidenceLen :: evidencePtr ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 (kind s) :: Nat.toB256 (row s) :: S) M gas ∧
      proofLen s ≤ 32768 ∧ start s + proofLen s ≤ size s := by
  obtain ⟨lo,hi⟩ := start_bounds s
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 109) (by decide) rfl p
  onorm at a
  have mask : 65535 &&& start s = start s := by unfold start; split <;> decide
  simp only [mask,List.set] at a
  obtain ⟨_,rfl,_⟩ := subWord a
  rw [diff lo (by omega)] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 110) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 111) (by decide) rfl p
  rw [diff (Nat.sub_le _ _) (by omega),Nat.sub_sub_self lo] at a
  onorm at a
  obtain ⟨_,rfl⟩ := loadWord a
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : pos s + (start s - 32) < 2^256),← proofLen] at p
  ow at p
  obr p with enough
  have small : proofLen s < 2^256 := cdw_lt ..
  onorm at enough
  have bound : proofLen s ≤ 32768 := by omega
  obtain ⟨_,_,_,eq,endBound⟩ := proofSlice hs bound p
  exact ⟨_,_,_,eq,bound,endBound⟩

/-- A successful split decodes a bounded row and kind, then slices exactly the
proof bytes named by the length word. Any remaining evidence stays separate. -/
theorem split (hp : pos s < 2^65) (hs : size s < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (size s) :: Nat.toB256 (pos s) :: tag :: S) M G)
      t_2470_c145 (.returned d)) :
    ∃ gas evidenceLen evidencePtr, d = St b (evidenceLen :: evidencePtr ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 (kind s) :: Nat.toB256 (row s) :: S) M gas ∧ row s < 2^128 ∧
      kind s ≤ 2 ∧ proofLen s ≤ 32768 ∧ start s + proofLen s ≤ size s := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 110) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 156) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,validRow,validKind⟩ := header hp a
  obtain ⟨bound,_,p⟩ := headerBranch (s := s) validKind p
  obtain ⟨_,_,_,eq,rest⟩ := splitProof hp hs p
  exact ⟨_,_,_,eq,validRow,bound,rest⟩

end Blanc.Lift.FlatSafeOwner.Sign
