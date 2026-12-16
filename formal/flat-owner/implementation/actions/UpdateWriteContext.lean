import FlatV.UpdateAdvance

/-! Forward walks for `_install`'s registration context: `planHash()` (113)
and `_domain()` (199) under a deep caller stack (with `_genesisMaterial()`
walked by `materialWide_fwd`), and the context encoder (200) for any target
and head words: `abi.encode(domain, target, h)` at `p`, its five words known. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A masked word written by an encoder is the word itself when it fits the mask. -/
macro "wmask" : tactic => `(tactic| first
  | rfl
  | (onorm <;> (try simp only [and128, mask128, and128l, and64l, mask64, and_64]) <;>
      first
        | rfl
        | exact Nat.mod_eq_of_lt ‹_›
        | omega
        | exact Nat.mod_eq_of_lt (by omega)
        | (congr 1; omega)
        | (congr 1; exact Nat.mod_eq_of_lt (by omega))))

/-- `planHash()` (entry 113) under any caller stack. -/
theorem planWide_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 900)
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
      (materialWide_fwd fork wf al (by omega) (by slen) (by omega)) Scr1.ret fun D q _ => ?_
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

/-- `_domain()` (entry 199) under any caller stack: `_domainOf(planHash())`. -/
theorem domainWide_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 160 ≤ L) (hf : f + 448 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 890)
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
    (planWide_fwd (L := K) fork (by omega) wf fp al (by omega) (by omega) (by omega) lo fin (by slen)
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

/-- The context encoder (entry 200): domain, target and the head's three words
at `h`, at `p`; returns `p + 160` with the five words known. The target, epoch
and write count fit their types (`ht`, `hep`, `hwr`), so the masks keep them. -/
theorem ctxEncAll_fwd {pp ph tg d : B256} {p h dom target hd ep wc f L : Nat}
    (fork : CoveredFork s.benvStat.fork)
    (hpp : pp = Nat.toB256 p) (hph : ph = Nat.toB256 h) (htg : tg = Nat.toB256 target) (hd' : d = Nat.toB256 dom)
    (ht : target < 2^128) (hep : ep < 2^64) (hwc : wc < 2^64)
    (H : WordsAt M h [hd, ep, wc]) (hh : h + 96 ≤ p) (h128 : 128 ≤ h) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 160 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pp :: ph :: tg :: d :: tag :: S) M G) t_49ec_c200
      (RetQ L 500 M S G (p + 160) p (fun m => WordsAt m p [dom, target, hd, ep, wc])) := by
  subst hpp hph htg hd'
  have push := fork.rules_push0
  have hcm := calc_mono hM
  obtain ⟨c0, c1, c2, -⟩ := H
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_49ec_c200
  fpay 17
  fwalk 3
  wr (p)
  pkeep kp p
  have W : WordsAt Mw p [dom] := ⟨vk, trivial⟩
  fpay 28
  fwalk 6
  wr (p + 32)
  pkeep kp p
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := target)
    (by simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact vk.trans (by wmask))
  fpay 43
  fwalk 9
  rd (h)
  rw [kp h (by omega), c0]
  fwalk 1
  wr (p + 64)
  pkeep kp p
  wsnoc W hd
  fpay 37
  fwalk 4
  rd (h + 32)
  rw [kp (h + 32) (by omega), c1]
  fwalk 4
  wr (p + 96)
  pkeep kp p
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := ep)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact vk.trans (by wmask))
  fpay 37
  fwalk 4
  rd (h + 64)
  rw [kp (h + 64) (by omega), c2]
  fwalk 4
  wr (p + 128)
  pkeep kp p
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := wc)
    (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
        exact vk.trans (by wmask))
  fpay 45
  fwalk 2
  refine Reaches.jump (g := t_0979_c10) rfl ?_
  try unfold t_0979_c10
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    kp, W, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.planWide_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.domainWide_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.ctxEncAll_fwd
