import FlatV.HookFields

namespace Blanc.Lift.FlatTransactionGuard.Hook.Envelope
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G len pos : Nat} {tag : B256} {S : List B256}

private theorem proofSlice {u v w x : B256}
    (hs : len < 2^64) (bound : proofLen s pos ≤ 32768)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (proofLen s pos) :: Nat.toB256 (start s pos) ::
      u :: v :: w :: x :: Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) ::
      Nat.toB256 len :: Nat.toB256 pos :: tag :: S) M G) t_0dbe_c12 (.done (.returned d))) :
    ∃ gas, d = St b (Nat.toB256 (len-(start s pos + proofLen s pos)) ::
      Nat.toB256 (pos+(start s pos + proofLen s pos)) ::
      Nat.toB256 (proofLen s pos) :: Nat.toB256 (proofPtr s pos) ::
      Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) :: S) M gas ∧ start s pos + proofLen s pos ≤ len := by
  have limits := start_bounds s pos
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 33) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 34) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,_,fits⟩ := region (left:=start s pos) (right:=start s pos + proofLen s pos)
    (len:=len) (by omega) (by omega) (by omega) a
  rw [Nat.add_sub_cancel_left] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 33) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 34) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,_,_⟩ := region (len:=len) (left:=start s pos + proofLen s pos) (right:=len)
    (by omega) (by omega) (by omega) a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl,fits⟩

private theorem splitProof {u v w x : B256}
    (hp : pos < 2^67) (hs : len < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (start s pos) :: Nat.toB256 0 ::
      u :: v :: w :: x :: Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) ::
      Nat.toB256 len :: Nat.toB256 pos :: tag :: S) M G) t_0d85_c12 (.done (.returned d))) :
    ∃ gas, d = St b (Nat.toB256 (len-(start s pos + proofLen s pos)) ::
      Nat.toB256 (pos+(start s pos + proofLen s pos)) ::
      Nat.toB256 (proofLen s pos) :: Nat.toB256 (proofPtr s pos) ::
      Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) :: S) M gas ∧
      proofLen s pos ≤ 32768 ∧ start s pos + proofLen s pos ≤ len := by
  obtain ⟨lo,hi⟩ := start_bounds s pos
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 46) (by decide) rfl p
  onorm at a
  have mask : 65535 &&& start s pos = start s pos := by unfold start; split <;> decide
  simp only [mask,List.set] at a
  obtain ⟨_,rfl,_⟩ := subWord a
  rw [Nat.toB256_sub_toB256 lo (by omega)] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 34) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 40) (by decide) rfl p
  rw [Nat.toB256_sub_toB256 (Nat.sub_le _ _) (by omega),Nat.sub_sub_self lo] at a
  onorm at a
  obtain ⟨_,rfl⟩ := loadWord a
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : pos + (start s pos - 32) < 2^256),← proofLen] at p
  ow at p
  obr p with enough
  have small : proofLen s pos < 2^256 := cdw_lt ..
  onorm at enough
  have bound : proofLen s pos ≤ 32768 := by omega
  obtain ⟨_,eq,endBound⟩ := proofSlice hs bound p
  exact ⟨_,eq,bound,endBound⟩

/-- A successful split decodes a bounded row and kind, then slices exactly the
proof bytes named by the length word. Any remaining evidence stays separate. -/
theorem split (hp : pos < 2^67) (hs : len < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 len :: Nat.toB256 pos :: tag :: S) M G)
      t_0d39_c43 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (len-(start s pos + proofLen s pos)) ::
      Nat.toB256 (pos+(start s pos + proofLen s pos)) ::
      Nat.toB256 (proofLen s pos) :: Nat.toB256 (proofPtr s pos) ::
      Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) :: S) M gas ∧ row s pos < 2^128 ∧
      kind s pos ≤ 2 ∧ proofLen s pos ≤ 32768 ∧ start s pos + proofLen s pos ≤ len := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 34) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 59) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,validRow,validKind⟩ := fields hp a
  obtain ⟨bound,_,p⟩ := headerBranch (s := s) validKind p
  obtain ⟨_,eq,rest⟩ := splitProof hp hs p
  exact ⟨_,eq,validRow,bound,rest⟩

end Blanc.Lift.FlatTransactionGuard.Hook.Envelope
