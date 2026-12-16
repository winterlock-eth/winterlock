import FlatV.LiveActive
import FlatV.LiveRowAt
import FlatV.RetireManager

/-! Forward walks of `_current(deadline)` (entry 168) and `_manager(row)`
(entry 119) for a row that is not era 1's genesis row. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_current(deadline)` passes when the block time is at most the deadline. -/
theorem current_fwd {t : Nat} (fork : CoveredFork s.benvStat.fork) (ok : s.benvStat.time.toNat ≤ t % 2^64)
    (room : S.length ≤ 1000) (gas : 100 ≤ G) :
    Reaches prog s (St b (Nat.toB256 t :: tag :: S) M G) t_16b2_c168 (Leaf0 M S G 100) := by
  have push := fork.rules_push0
  unfold t_16b2_c168
  fpay 41
  gwalk 8
  refine Reaches.branchTo_cases (g := t_16f6_c29) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    have h' := eqCheck_eq_zero h
    rw [← toB256_toNat s.benvStat.time] at h'
    have lt := B256.toNat_lt s.benvStat.time
    onorm at h'
    simp only [Nat.reducePow] at lt
    bits
    omega
  · try unfold t_16f6_c29
    fpay 21
    fwalk 2
    exact Reaches.ret ⟨_, _, rfl, by omega⟩

/-- `_manager(row)` passes for a managing row with an active profile. -/
theorem manager_fwd {z f L : Nat} (fork : CoveredFork s.benvStat.fork) (hz : z < 2^128)
    (ng : ¬ genesisFlag (sto b s.currentTarget) z (eraWord (sto b s.currentTarget)))
    (mgr : Manager s b (Nat.toB256 z)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 768 ≤ L) (hf : f + 1920 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 900)
    (gas : 70000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 z :: tag :: S) M G) t_164d_c119 (Ret0 L 70000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have nat : (Nat.toB256 z).toNat = z := by rw [toNat_toB256']; exact Nat.mod_eq_of_lt (by omega)
  unfold Manager at mgr
  rw [nat] at mgr
  obtain ⟨bit, act⟩ := mgr
  have cL := calc_mono (show L - 768 ≤ L by omega)
  unfold t_164d_c119
  fpay 30
  fwalk 5
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L - 768) fork (by omega) hz ng wf fp al (by omega) (by omega) (by omega) lo (by slen)
      (by omega) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, x, y, fe, sa1, eq1, at1, room1, flo, fhi, keep1⟩ :=
    rowLookup (n := 0) fork ⟨wf, fp, lo, by omega⟩ hz run
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  clear eq1 run
  have fp1 : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have cap1 := af1.cap
  have cm1 := calc_mono cap1
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have al1 := af1.al
  try unfold t_1657_c119
  fpay 59
  fwalk 1
  refine Reaches.mread (i' := x) (n := _) (by onorm <;> omega) rfl al1 (by omega) (by wroom) ?_
  rw [at1.ptr]
  fwalk 3
  refine Reaches.mread (i' := y + 160) (n := _) (by onorm <;> omega) rfl al1 (by omega) (by wroom) ?_
  rw [at1.rights]
  fwalk 8
  refine Reaches.branchTo_cases (g := t_1677_c27) rfl (fun _ => ?_) (fun h => ?_)
  · try unfold t_166a_c119
    fpay 35
    fwalk 2
    refine Reaches.mread (i' := y) (n := _) (by onorm <;> omega) rfl al1 (by omega) (by wroom) ?_
    rw [at1.id]
    fwalk 3
    refine Reaches.callRet (j := 83) (g := t_1010_c83) rfl
      (active_fwd fork (rowView_id_lt s b z) hLb room1.wf fp1 al1 hL (by omega) (by omega) (by omega) fin1
        (by slen) (by omega)) Ret1.ret fun D q run => ?_
    obtain ⟨_, x2, m2, g2, e2, af2, hg2⟩ := q
    cases e2
    obtain ⟨a2, _, _, _, sa2, eq2, _, _, _, _⟩ :=
      activeRun (n := 0) fork (rowView_id_lt s b z) ⟨room1.wf, fp1, by omega, by omega⟩ run
    have hx2 := (List.cons.inj (St.stack_inj eq2)).1
    subst hx2
    have act1 : Active s b1 (rowView s b z).id := (Active.state sb1 _).2 act
    rw [if_pos act1]
    have cm2 := calc_mono af2.cap
    try unfold t_1675_c119
    fpay 31
    fwalk 2
    try unfold t_1677_c27
    fwalk 3
    refine Reaches.branchTo_cases (g := t_16ae_c28) rfl (fun h => ?_) (fun _ => ?_)
    · exfalso
      revert h
      first | decide | (onorm; simp)
    · try unfold t_16ae_c28
      fpay 23
      fwalk 3
      exact Reaches.ret ⟨_, _, _, rfl, af2.trans (by have := af1.grow; omega) (Nat.le_refl _), by omega⟩
  · exfalso
    apply h
    have one : (rowView s b z).rights % 2 = 1 := bit
    rw [lit_eq _ (by decide), show Bytes.toNat [1] = 1 from rfl, and_one, one]
    first | decide | rfl | (onorm; simp)

end Blanc.Lift.FlatSafeOwner.Live
