import FlatV.HookSlice
import FlatV.RetireHash

namespace Blanc.Lift.FlatTransactionGuard.Hook.Envelope
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pos : Nat} {tag : B256} {S : List B256}

def row (s : Sevm) (pos : Nat) := cdw s pos
def kind (s : Sevm) (pos : Nat) := cdw s (pos+32)
def start (s : Sevm) (pos : Nat) := if kind s pos = 2 then 128 else 416
def proofLen (s : Sevm) (pos : Nat) := cdw s (pos + (start s pos - 32))
def proofPtr (s : Sevm) (pos : Nat) := pos + start s pos

private theorem narrow {v : Nat} (width : v < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 v :: tag :: S) M G)
      t_13bd_c64 (.returned d)) : ∃ gas, d = St b S M gas ∧ v < 256 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  onorm at h
  exact ⟨_,rfl,by omega⟩

theorem fields {last : B256} (hp : pos < 2^67)
    (run : SFunc.Run prog s (St b (Nat.toB256 pos :: last :: tag :: S) M G)
      t_1492_c59 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) :: S) M gas ∧
      row s pos < 2^128 ∧ kind s pos < 256 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with small
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=64) (by decide) rfl p
  onorm at small a
  obtain ⟨_,rfl,n⟩ := narrow (cdw_lt ..) a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  have full := cdw_lt s pos
  have limit : cdw s pos &&& (2^128-1) ≤ 2^128-1 := Nat.and_le_right
  simp only [Nat.reducePow,Nat.reduceSub] at limit
  exact ⟨_,rfl,by unfold row; omega,n⟩

theorem start_bounds (s : Sevm) (pos : Nat) : 32 ≤ start s pos ∧ start s pos ≤ 416 := by
  unfold start
  split <;> decide

theorem headerBranch {u v w x y z : B256}
    (hk : kind s pos < 256)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) ::
      u :: v :: w :: x :: y :: z :: S) M G) t_0d59_c43 (.done (.returned d))) :
    kind s pos ≤ 2 ∧ ∃ g, SFunc.RunCut prog s [] (St b (Nat.toB256 (start s pos) :: Nat.toB256 0 ::
      u :: v :: w :: x :: Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) :: S) M g)
      t_0d85_c12 (.done (.returned d)) := by
  ow at p
  obr p with enough
  onorm at enough
  refine ⟨by omega,?_⟩
  ow at p
  rcases ric_branch p with ⟨ne,_,p⟩ | ⟨eq,_,p⟩
  · onorm at ne
    rw [mask8,Nat.mod_eq_of_lt hk] at ne
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    rw [start,ite_eq_right (by omega : kind s pos ≠ 2)]
    exact ⟨_,p⟩
  onorm at eq
  rw [mask8,Nat.mod_eq_of_lt hk] at eq
  obtain ⟨_,p⟩ := ric_dest p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_push step
  rw [start,ite_eq_left (by omega : kind s pos = 2)]
  exact ⟨_,p⟩

end Blanc.Lift.FlatTransactionGuard.Hook.Envelope
