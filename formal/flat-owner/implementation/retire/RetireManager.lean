import FlatV.RetireGate
import FlatV.RowLookup

/-! `_manager(row)`: the row `rowAt` returns has the manage bit and an active profile,
or the call reverts with `NoManager`. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The row `row` manages: the row `rowAt` returns has the manage bit and an active profile. -/
def Manager (s : Sevm) (b : Devm) (row : B256) : Prop :=
  (rowView s b row.toNat).rights % 2 = 1 ∧ Active s b (rowView s b row.toNat).id

theorem rawRow_id_lt (s : Sevm) (b : Devm) (z : Nat) : (rawRow s b z).id < 2^256 := by
  unfold rawRow
  dsimp only
  split
  · split
    · exact (by decide : (0:Nat) < 2^256)
    · show Flat.Storage.lsfId < 2^256
      decide
  · simp only [loadData]
    split
    · exact sto_lt ..
    · unfold Flat.Storage.builtinId
      split
      · decide
      split <;> decide

theorem rowView_id_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).id < 2^256 := by
  unfold rowView
  dsimp only
  split
  · exact rawRow_id_lt s b z
  · exact (by decide : (0:Nat) < 2^256)

theorem Manager.state {a : Devm} (h : a.state = b.state) (z : B256) : Manager s a z ↔ Manager s b z := by
  unfold Manager
  have e : rowView s a z.toNat = rowView s b z.toNat := by
    unfold rowView rawRow genesisData
    rw [sto_state h, genesisMaterial_state h]
  rw [e, Active.state h]

theorem and_one (n : Nat) : Nat.toB256 1 &&& Nat.toB256 n = Nat.toB256 (n % 2) := by
  have mask (k : Nat) : 1 &&& k = k % 2 := by
    rw [Nat.and_comm]
    exact and_low_mask k 1
  onorm
  rw [mask]
  congr 1
  omega

/-- Bytes `_manager` may allocate: `rowAt` and then `active`. -/
def managerSpace : Nat := 8192 + 768

theorem manager_check {z f n : Nat} (fork : CoveredFork s.benvStat.fork) (hz : z < 2^128)
    (room : Room M f (8192+(768+n)))
    (run : SFunc.Run prog s (St b (Nat.toB256 z :: tag :: S) M G) t_164d_c119 (.returned d)) :
    Manager s b (Nat.toB256 z) ∧ ∃ a m g fe, a.state = b.state ∧ d = St a S m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + managerSpace ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 100) (by decide) rfl p
  obtain ⟨a1,m1,_,x,y,f1,sa1,rfl,at1,r1,l1,u1,k1⟩ := rowLookup (n := 768+n) fork room hz e
  clear e
  have pt := at1.ptr
  have pr := at1.rights
  have pid := at1.id
  unfold mword at pt pr pid
  have h2 := r1.high
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  ow at p
  mnorm [pt, pr, and_one, List.set] at p
  obrto p with bit
  · ow at p
    mnorm [pid, List.set] at p
    obtain ⟨_,_,e,p⟩ := enter (k := 83) (by decide) rfl p
    have k0 : Keeps m1 (((m1.extend x 32).extend (y + 160) 32).extend y 32) f1 := by
      intro i a h
      unfold mword
      mem_simp
    obtain ⟨a2,m2,_,f2,sa2,rfl,r2,l2,u2,k2⟩ := activeRun (n := n) fork (rowView_id_lt s b z)
      ⟨by mem_disch, by mem_simp; exact fp1, lo1, h2⟩ e
    clear e
    ow at p
    obrto p with ok
    · ow at p
      exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    have one : (rowView s b z).rights % 2 = 1 := by
      rw [flag_eq_zero] at bit
      omega
    have act : Active s a1 (rowView s b z).id := by
      have h := eqCheck_eq_zero (eqCheck_ne_zero ok)
      rw [ne_eq, flag_eq_zero, not_not] at h
      exact h
    rw [Active.state sa1] at act
    have nat : (Nat.toB256 z).toNat = z := by
      rw [toNat_toB256']
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨⟨by rw [nat]; exact one,by rw [nat]; exact act⟩,a2,m2,_,f2,sa2.trans sa1,rfl,r2,by omega,by unfold managerSpace; omega,
      k1.thenKeep (k0.thenKeep k2 (le_refl _)) (by omega)⟩
  · ow at p
    obrto p with bad
    · ow at p
      exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    exact (bit (eqCheck_ne_zero bad)).elim

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.manager_check
