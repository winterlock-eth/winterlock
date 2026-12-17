import FlatV.RecoverEntry
import FlatV.ResetCopy

/-! Forward walks of the plan copy `abi.decode` of `Plan calldata next` into memory
(entry 123), of the segment from the release's `_verify` to the jump into entry 124
(the plan copy, a zeroed key and `_root(next)`, mirroring `Reset.root`), and of the
`uint128` decoding of `next.row` (entry 94). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The allocation check of a fresh four-word struct passes: the new free pointer
`y + 128` neither wraps nor exceeds `2^64 - 1`. -/
theorem alloc_ok {x y m : B256} (hx : x.toNat = y.toNat + 128) (hm : m.toNat = 2^64 - 1)
    (hy : y.toNat + 128 < 2^64) : B256.eqCheck (B256.ltCheck x y ||| B256.gtCheck x m) 0 ≠ 0 := by
  have h1 : ¬ x < y := by rw [B256.lt_iff_toNat_lt_toNat]; omega
  have h2 : ¬ m < x := by rw [B256.lt_iff_toNat_lt_toNat]; omega
  unfold B256.ltCheck B256.gtCheck
  simp only [gt_iff_lt, h1, h2, ↓reduceIte]
  decide

/-- Restate the top word of the stack. -/
theorem Reaches.topR {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {x y : B256} (h : x = y)
    (k : Reaches fs s (St b (y :: S) M G) f P) : Reaches fs s (St b (x :: S) M G) f P := h ▸ k

/-- Restate the second word of the stack. -/
theorem Reaches.secondR {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {d x y : B256} (h : x = y)
    (k : Reaches fs s (St b (d :: y :: S) M G) f P) : Reaches fs s (St b (d :: x :: S) M G) f P := h ▸ k

/-- The plan's words carry across a write outside them. -/
theorem planAt_carry {m m' : Mem} {P i : Nat} (h : Reset.PlanAt m P s)
    (kk : ∀ j, j + 32 ≤ i ∨ i + 32 ≤ j → mword m' j = mword m j) (sep : P + 128 ≤ i ∨ i + 32 ≤ P) :
    Reset.PlanAt m' P s :=
  ⟨(kk P (by omega)).trans h.era, (kk (P+32) (by omega)).trans h.row,
   (kk (P+64) (by omega)).trans h.profile, (kk (P+96) (by omega)).trans h.material⟩

/-- `abi.decode` of `Plan calldata next` (at calldata 36, calldata end `ev`) into a fresh
four-word struct at the free pointer (entry 123). `Reset.planCopy` on the run gives the
returned pointer, the new free pointer and the words (`PlanAt`). -/
theorem copy {ev : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (shape : ResetShape s)
    (hev : ev = Nat.toB256 s.data.length) (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (al : M.size % 32 = 0) (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 128 ≤ L) (lo : 128 ≤ f)
    (fin : f ≤ M.size) (room : S.length ≤ 900)
    (gas : 1000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 36 :: ev :: tag :: S) M G) t_446b_c123 (Ret1 L 1000 M S G) := by
  subst hev
  have push := fork.rules_push0
  have hl := shape.size
  have hh := shape.head
  have hcm := calc_mono hM
  unfold t_446b_c123
  fpay 47
  cwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_447c_c123
  fpay 65
  fwalk 3
  rdfp
  fwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exact absurd h (alloc_ok (by onorm) (by decide) (by onorm; omega))
  try unfold t_44c5_c123
  fpay 14
  fwalk 2
  wrfp (f + 128)
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 36) (by decide) shape.era (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_44d1_c123
  fpay 14
  fwalk 2
  wr (f)
  fpay 33
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 68) (by decide) shape.row (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_44df_c123
  fpay 20
  fwalk 4
  wr (f + 32)
  fpay 34
  fwalk 8
  wr (f + 64)
  fpay 43
  fwalk 11
  wr (f + 96)
  fpay 28
  fwalk 4
  ret1

set_option hygiene false in
/-- Carry `keep` (every word in `[128, f + 128)`) across the last write. -/
macro "kcarry" : tactic => `(tactic|
  replace keep := fun i (h1 : 128 ≤ i) (h2 : i + 32 ≤ f + 128) => (kk i (by omega)).trans (keep i h1 h2))

/-- From the release's end (after `_verify`) to the acceptance: the plan copied to the
free pointer `f`, a zeroed key at `f + 128`, `_root(next)` at `f + 320` and the jump into
entry 124 (mirrors `Reset.root`). -/
theorem root {E x f L : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (shape : ResetShape s)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM0 : M.size + 1024 ≤ L) (hf : f + 1024 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 4000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ m g, After L M m → Keeps M m f → Reset.PlanAt m f s → Reset.RootAt m (f+320) s →
      mword m 64 = Nat.toB256 (f+512) →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 4000 →
      Reaches prog s (St b (Nat.toB256 (f+320) :: Nat.toB256 2177 :: Nat.toB256 E :: Nat.toB256 x ::
        Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: tag :: S) m g) t_086d_c124 P) :
    Reaches prog s (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) ::
      Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_07ef_c8 P := by
  have push := fork.rules_push0
  have hl := shape.size
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  unfold t_07ef_c8
  fpay 51
  cwalk 12
  refine Reaches.callRet (j := 123) (g := t_446b_c123) rfl
    (copy fork shape (by wv) hLb wf fp al hL hM (by omega) lo fin (by slen) (by omega)) Ret1.ret
    fun D q run => ?_
  obtain ⟨m1, g1, rfl, room1, keep1, plan1, _, _⟩ := Reset.planCopy (n := 0) ⟨wf, fp, lo, by omega⟩ run
  clear run
  obtain ⟨_, _, m1', g1', e1, af1, hg1⟩ := q
  have e1' := Outcome.returned_inj e1
  have hm1 := St.memory_inj e1'
  have hg1e := St.gas_inj e1'
  subst hm1 hg1e
  clear e1 e1'
  have fp1 : mword m1 64 = Nat.toB256 (f + 128) := room1.free
  have fin1 : f + 128 ≤ m1.size := by
    have := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have fp := fp1
  have wf := room1.wf
  have al := af1.al
  have grow1 := af1.grow
  have hM : m1.size ≤ L := af1.cap
  have hcm := calc_mono hM
  have keep : ∀ i, 128 ≤ i → i + 32 ≤ f + 128 → mword m1 i = mword m1 i := fun _ _ _ => rfl
  -- the zeroed key at `f + 128`
  try unfold t_0804_c8
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 320)
  kcarry
  fpay 18
  fwalk 3
  wr (f + 128)
  kcarry
  fpay 25
  fwalk 5
  wr (f + 160)
  kcarry
  fpay 25
  fwalk 5
  wr (f + 192)
  kcarry
  fpay 25
  fwalk 5
  wr (f + 224)
  kcarry
  fpay 25
  fwalk 5
  wr (f + 256)
  kcarry
  fpay 28
  fwalk 6
  wr (f + 288)
  kcarry
  -- `_root(next)` at `f + 320`
  fpay 33
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 512)
  kcarry
  fpay 25
  fwalk 3
  rd (f + 64)
  rw [(keep (f + 64) (by omega) (by omega)).trans plan1.profile]
  fwalk 1
  wr (f + 320)
  kcarry
  have r0 : mword Mw (f + 320) = Nat.toB256 (cdw s 100) := vk
  fpay 34
  fwalk 4
  rd (f + 96)
  rw [(keep (f + 96) (by omega) (by omega)).trans plan1.material]
  fwalk 3
  wr (f + 352)
  kcarry
  carry r0 (f + 320)
  have r1 : mword Mw (f + 352) = Nat.toB256 (cdw s 132) := vk
  fpay 27
  fwalk 6
  wr (f + 384)
  kcarry
  carry r0 (f + 320)
  carry r1 (f + 352)
  have r2 : mword Mw (f + 384) = Nat.toB256 0 := vk.trans (by wv)
  fpay 25
  fwalk 5
  wr (f + 416)
  kcarry
  carry r0 (f + 320)
  carry r1 (f + 352)
  carry r2 (f + 384)
  have r3 : mword Mw (f + 416) = Nat.toB256 0 := vk.trans (by wv)
  fpay 19
  fwalk 3
  wr (f + 448)
  kcarry
  carry r0 (f + 320)
  carry r1 (f + 352)
  carry r2 (f + 384)
  carry r3 (f + 416)
  have r4 : mword Mw (f + 448) = Nat.toB256 0 := vk.trans (by wv)
  fpay 22
  fwalk 4
  wr (f + 480)
  kcarry
  carry r0 (f + 320)
  carry r1 (f + 352)
  carry r2 (f + 384)
  carry r3 (f + 416)
  carry r4 (f + 448)
  have r5 : mword Mw (f + 480) = Nat.toB256 3 := vk.trans (by wv)
  fpay 20
  fwalk 1
  refine Reaches.jump (g := t_086d_c124) rfl ?_
  try onorm
  refine k _ _ (After.of wf al (by omega) fp (by omega) (by omega) hM hLb)
    (fun i h1 h2 => (keep i h1 (by omega)).trans (keep1 i h1 h2))
    ⟨(keep f lo (by omega)).trans plan1.era, (keep (f + 32) (by omega) (by omega)).trans plan1.row,
     (keep (f + 64) (by omega) (by omega)).trans plan1.profile,
     (keep (f + 96) (by omega) (by omega)).trans plan1.material⟩
    ⟨r0, r1, r2, r3, r4, r5⟩ fp (by omega)

/-- Entry 94: the `uint128` word `next.row` at calldata 68. -/
theorem rowArg (fork : CoveredFork s.benvStat.fork) (hr : cdw s 68 < 2^128) (room : S.length ≤ 900)
    (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 68 :: Nat.toB256 100 :: tag :: S) M G) t_409e_c94 (Leaf1 M S G 400) := by
  have push := fork.rules_push0
  unfold t_409e_c94
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_40ae_c94
  fpay 28
  fwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 68) (by decide) hr (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_0460_c3
  fpay 31
  fwalk 6
  exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
