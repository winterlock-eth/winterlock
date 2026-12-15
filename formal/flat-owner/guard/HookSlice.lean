import FlatV.PreviewEntry
import FlatV.BundleRead
import OwnerEvm.ReturnWord

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem le {a b : B256} (h : (a >? b) =? 0 ≠ 0) : a.toNat ≤ b.toNat := by
  have cmp := eqCheck_ne_zero h
  by_contra bad
  have gt : a > b := B256.lt_iff_toNat_lt_toNat.mpr (Nat.lt_of_not_ge bad)
  simp only [B256.gtCheck,gt,↓reduceIte] at cmp
  contradiction

theorem cutSlice {ptr len a z : B256}
    (run : SFunc.Run prog s (St b (ptr :: len :: a :: z :: tag :: S) M G) t_0f7d_c31 (.returned d)) :
    ∃ gas, d = St b ((z - a) :: (ptr + a) :: S) M gas ∧ a.toNat ≤ z.toNat ∧ z.toNat ≤ len.toNat := by
  have p := run.cut
  ow at p
  obr p with lo
  ow at p
  obr p with hi
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [B256.add_comm (xs := ptr)]
  exact ⟨_,rfl,le lo,le hi⟩

theorem loadWord {ptr : B256}
    (run : SFunc.Run prog s (St b (ptr :: Nat.toB256 32 :: tag :: S) M G) t_106f_c35 (.returned d)) :
    ∃ gas, d = St b (Sevm.dataWord s ptr :: S) M gas := by
  have p := run.cut
  ow at p
  obrto p with h
  · onorm at h
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

theorem addWord {x y : B256}
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_0f6a_c30 (.returned d)) :
    ∃ gas, d = St b ((x + y) :: S) M gas ∧ x.toNat+y.toNat < 2^256 := by
  have p := run.cut
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [B256.add_comm (xs := x)]
  refine ⟨_,rfl,?_⟩
  have cmp := le h
  have hx := B256.toNat_lt x
  have hy := B256.toNat_lt y
  rw [B256.toNat_add,Nat.lo] at cmp
  omega

theorem subWord {x y : B256}
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_1014_c40 (.returned d)) :
    ∃ gas, d = St b ((x - y) :: S) M gas ∧ y.toNat ≤ x.toNat := by
  have p := run.cut
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,rfl,?_⟩
  have cmp := le h
  have hx := B256.toNat_lt x
  have hy := B256.toNat_lt y
  rw [B256.toNat_sub,Nat.lo] at cmp
  omega

theorem region {base len left right : Nat}
    (wide : len < 2^256) (stop : right < 2^256) (start : left < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 base :: Nat.toB256 len :: Nat.toB256 left ::
      Nat.toB256 right :: tag :: S) M G) t_0f7d_c31 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (right-left) :: Nat.toB256 (base+left) :: S) M gas ∧
      left ≤ right ∧ right ≤ len := by
  obtain ⟨_,rfl,lo,hi⟩ := cutSlice run
  rw [B256.toNat_toB256_of_lt start,B256.toNat_toB256_of_lt stop] at lo
  rw [B256.toNat_toB256_of_lt stop,B256.toNat_toB256_of_lt wide] at hi
  rw [Nat.toB256_sub_toB256 lo stop,add_eq]
  exact ⟨_,rfl,lo,hi⟩

/-- The compiler's common address validator. -/
theorem address {v : Nat} (width : v < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 v :: tag :: S) M G)
      t_0bf9_c56 (.returned d)) : ∃ gas, d = St b S M gas ∧ v < 2^160 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  onorm at h
  exact ⟨_,rfl,by omega⟩

theorem readOwner {base : Nat} {last : B256} (small : base < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 base :: last :: tag :: S) M G)
      t_1027_c51 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (cdw s base) :: S) M gas ∧ cdw s base < 2^160 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=56) (by decide) rfl p
  rw [dataWord_eq,Nat.mod_eq_of_lt small] at a
  obtain ⟨_,rfl,bound⟩ := address (cdw_lt ..) a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl,bound⟩

end Blanc.Lift.FlatTransactionGuard.Hook
