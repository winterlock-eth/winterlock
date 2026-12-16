import FlatV.LiveExt
import FlatV.LiveLeaf
import FlatV.LivePlan

/-! Forward walks of `_genesisPlan(material)` (entry 185, with the hash tail
24), `planHash()` (113), `_domainOf(plan)` (203, tail 24) and `_domain()`
(199) for any memory below the cap. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_genesisPlan(material)`: the plan at `f`, its encoding at `f+128`,
hashed. -/
theorem genesisPlanAny_fwd {v : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 1000)
    (gas : 1400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (v :: tag :: S) M G) t_1400_c185 (Ret1 L 1400 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1400_c185
  fpay 35
  fwalk 3
  rdfp
  fwalk 5
  wrfp (f + 128)
  fpay 19
  fwalk 3
  wr (f)
  fpay 30
  fwalk 7
  wr (f + 32)
  fpay 28
  fwalk 6
  wr (f + 64)
  fpay 28
  fwalk 6
  wr (f + 96)
  fpay 34
  fwalk 1
  rdfp
  fwalk 6
  wr (f + 160)
  fpay 40
  fwalk 1
  rd (f + 32)
  fwalk 8
  wr (f + 192)
  fpay 34
  fwalk 1
  rd (f + 64)
  fwalk 6
  wr (f + 224)
  fpay 22
  rd (f + 96)
  fwalk 3
  wr (f + 256)
  fpay 44
  fwalk 3
  try unfold t_147f_c24
  fwalk 2
  rdfp
  fwalk 6
  wr (f + 128)
  have v128 := vk
  fpay 16
  fwalk 2
  wrfp (f + 288)
  carry v128 (f + 128)
  fpay 346
  fwalk 1
  rd (f + 128)
  rw [v128]
  fwalk 3
  kc (f + 160) 128 54
  fwalk 5
  ret1

/-- `genesisPlanAny_fwd` for memory already holding the free pointer's word. -/
theorem genesisPlan_fwd {v : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 1000)
    (gas : 1400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (v :: tag :: S) M G) t_1400_c185 (Ret1 L 1400 M S G) :=
  genesisPlanAny_fwd (big := by omega) fork hLb wf fp al hL hM hf lo room gas

/-- `_genesisMaterial()` as a scratch-only callee. -/
theorem material_fwd (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M) (al : M.size % 32 = 0)
    (big : 64 ≤ M.size) (room : S.length ≤ 48) (gas : 2800 ≤ G) :
    Reaches prog s (St b (tag :: S) M G) t_13e9_c142 (Scr1 M S G 2800) :=
  materialRun fork rfl al (by omega) room gas fun u v m g _ sz wfm km hg =>
    ⟨u, v, m, g, rfl, sz, ⟨wfm wf, fun j hj => km wf j (by omega)⟩, hg⟩

/-- `planHash()`: slot 1 after a reset, otherwise the genesis plan. -/
theorem plan_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 44)
    (gas : 7000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (tag :: S) M G) t_0400_c113 (Ret1 L 7000 M S G) := by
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
    ret1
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
    have fin : f ≤ Ms.size := by rw [szs]; exact fin
    have hcs : calculateMemoryGasCost Ms.size = calculateMemoryGasCost M.size := by rw [szs]
    try unfold t_0424_c113
    fpay 22
    fwalk 2
    refine Reaches.callRet (j := 185) (g := t_1400_c185) rfl
      (genesisPlan_fwd fork hLb wf fp al hL hM hf lo fin (by slen) (by omega)) Ret1.ret fun D q _ => ?_
    obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
    cases e2
    have cm2 := calc_mono af2.cap
    try unfold t_0429_c113
    fpay 27
    fwalk 4
    exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `_domainOf(plan)`: the EIP-712 domain words at `f+32`, hashed. -/
theorem domainOf_fwd {v : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 160 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 1000)
    (gas : 1000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (v :: tag :: S) M G) t_3880_c203 (Ret1 L 1000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_3880_c203
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wr (f + 32)
  fpay 30
  gwalk 7
  wr (f + 64)
  fpay 21
  gwalk 4
  wr (f + 96)
  fpay 25
  fwalk 5
  wr (f + 128)
  fpay 57
  fwalk 4
  try simp only [List.set, Fin.val_zero, Fin.isValue]
  fwalk 1
  refine Reaches.jump (g := t_147f_c24) rfl ?_
  try unfold t_147f_c24
  fwalk 2
  rdfp
  fwalk 6
  wr (f)
  have v0 := vk
  fpay 16
  fwalk 2
  wrfp (f + 160)
  carry v0 f
  fpay 346
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 128 54
  fwalk 5
  ret1

/-- `_domain()`: `_domainOf(planHash())`. -/
theorem domain_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 160 ≤ L) (hf : f + 448 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 40)
    (gas : 8500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (tag :: S) M G) t_391f_c199 (Ret1 L 8500 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_391f_c199
  fpay 30
  fwalk 5
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 160 := ⟨L - 160, by omega⟩
  have cK := calc_mono (show K ≤ K + 160 by omega)
  refine Reaches.callRet (j := 113) (g := t_0400_c113) rfl
    (plan_fwd (L := K) fork (by omega) wf fp al (by omega) (by omega) (by omega) lo fin (by slen)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨_, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨wf1, al1, grow1, lo1, fin1, cap1⟩ := af1
  have cm1 := calc_mono (show m1.size ≤ K + 160 by omega)
  try unfold t_392b_c199
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 203) (g := t_3880_c203) rfl
    (domainOf_fwd (f := (mword m1 64).toNat) fork hLb wf1 (toB256_toNat _).symm al1 hL (by omega) (by omega)
      lo1 fin1 (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0429_c199
  fpay 27
  fwalk 4
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
