import FlatV.ViewRead
import FlatV.LiveActive
import FlatV.LivePlanHash

/-! `planHash()` (entry 113) and `active(id)` (entries 83 and 18) from the
memory a getter call starts with: the free pointer (128) above the memory
size (96). Their walks in `progress/` assume the free pointer inside memory
and end in `Ret1`; a branch that returns without allocating keeps the fresh
memory, so these copies end in `RetW` (`Ret1` without that fact). The
allocating branches reuse the `progress/` walks in their `Any` form. -/

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `planHash()`: slot 1 after a reset, otherwise the genesis plan. -/
theorem planW_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 36)
    (gas : 7000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (tag :: S) M G) t_0400_c113 (RetW L 7000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_0400_c113
  fpay 16
  fwalk 3
  sl
  fpay 32
  fwalk 4
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_0413_c113
    fpay 15
    fwalk 2
    sl
    fpay 21
    fwalk 1
    retw
  · try unfold t_0419_c113
    fpay 28
    fwalk 4
    refine Reaches.callRet (j := 142) (g := t_13e9_c142) rfl
      (material_fwd fork wf al (by omega) (by slen) (by omega)) Scr1.ret fun D q _ => ?_
    obtain ⟨_, _, Ms, gs, es, szs, scs, hgs⟩ := q
    cases es
    have fp := (scs.same 64 (by omega)).trans fp
    have wf := scs.wf
    have al : Ms.size % 32 = 0 := by rw [szs]; exact al
    have hM : Ms.size ≤ L := by rw [szs]; exact hM
    have hcs : calculateMemoryGasCost Ms.size = calculateMemoryGasCost M.size := by rw [szs]
    try unfold t_0424_c113
    fpay 22
    fwalk 2
    refine Reaches.callRet (j := 185) (g := t_1400_c185) rfl
      (genesisPlanAny_fwd fork hLb wf fp al hL hM hf lo (by omega) (by slen) (by omega)) Ret1.ret
      fun D q _ => ?_
    obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
    cases e2
    have cm2 := calc_mono af2.cap
    try unfold t_0429_c113
    fpay 27
    fwalk 4
    exact Reaches.ret ⟨_, _, _, _, rfl, Grown.of_after (af2.trans (by omega) (Nat.le_refl _)), by omega⟩

/-- `active(id)` from the status test on (entry 18). -/
theorem active18W_fwd {w z : B256} {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 768 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
    (room : S.length ≤ 970) (gas : 35000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (w :: z :: Nat.toB256 id :: tag :: S) M G) t_1040_c18 (RetW L 35000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1040_c18
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1047_c18
    fpay 35
    fwalk 6
    refine Reaches.callRet (j := 130) (g := t_1d1e_c130) rfl
      (profileAny_fwd fork hLb wf fp al hL hM hf lo big (by slen) (by omega)) Ret1.ret fun D q run => ?_
    obtain ⟨_, x1, m1, g1, e1, af1, hg1⟩ := q
    cases e1
    obtain ⟨_, _, _, _, room1, _, _, eq1⟩ := profileRun (n := 0) fork hid ⟨wf, fp, lo, by omega⟩ run
    have hx := (List.cons.inj (St.stack_inj eq1)).1
    subst hx
    have hm := St.memory_inj eq1
    have fp1 : mword m1 64 = Nat.toB256 (f + profileSpace id) := by rw [hm]; exact room1.free
    have sp := profileSpace_le id
    have fin1 : f + profileSpace id ≤ m1.size := by
      have := af1.fin
      rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have cm1 := calc_mono af1.cap
    try unfold t_054f_c18
    fpay 22
    fwalk 2
    refine Reaches.callRet (j := 131) (g := t_1905_c131) rfl
      (present131_fwd fork rfl (by have := af1.cap; omega) af1.wf fp1 af1.al (by omega) (by omega) (by slen)
        (by omega)) Scr1.ret fun D q _ => ?_
    obtain ⟨_, _, m2, g2, e2, sz2, sc2, hg2⟩ := q
    cases e2
    have cs2 := congrArg calculateMemoryGasCost sz2
    try unfold t_0a22_c11
    fpay 29
    fwalk 5
    exact Reaches.ret ⟨_, _, _, _, rfl,
      Grown.of_after ((af1.scratch sz2 sc2).trans (by omega) (Nat.le_refl _)), by omega⟩
  · try unfold t_0a22_c11
    fpay 29
    fwalk 5
    retw

/-- `active(id)` (entry 83). -/
theorem activeW_fwd {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 768 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 960)
    (gas : 43000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1010_c83 (RetW L 43000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1010_c83
  fpay 30
  fwalk 5
  refine Reaches.callRet (j := 164) (g := t_1899_c164) rfl
    (admitted_fwd fork rfl wf fp al (by omega) (by slen) (by omega)) Scr1.ret fun D q _ => ?_
  scr q
  try unfold t_101a_c83
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_1040_c18) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1021_c83
    fpay 20
    fwalk 4
    wr (0)
    fpay 16
    fwalk 2
    wr (32)
    fpay 58
    fwalk 2
    kc (0) 64 42
    sl
    fpay 50
    fwalk 6
    exact Reaches.mono (active18W_fwd fork hid hLb wf fp al hL hM hf lo (by omega) (by slen) (by omega))
      fun o h => RetW.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
  · exact Reaches.mono (active18W_fwd fork hid hLb wf fp al hL hM hf lo (by omega) (by slen) (by omega))
      fun o h => RetW.from h (by omega) (by omega) (by decide) (Nat.le_refl _)

end Blanc.Lift.FlatSafeOwner.Views
