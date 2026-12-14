import FlatV.SignDefs

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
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
    (run : SFunc.Run prog s (St b (ptr :: len :: a :: z :: tag :: S) M G) t_34db_c109 (.returned d)) :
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
    (run : SFunc.Run prog s (St b (ptr :: Nat.toB256 32 :: tag :: S) M G) t_3502_c110 (.returned d)) :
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
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_353e_c111 (.returned d)) :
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
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_37de_c108 (.returned d)) :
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

end Blanc.Lift.FlatSafeOwner.Sign
