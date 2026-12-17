import FlatV.RecoverCopy
import FlatV.ResetBegin
import FlatV.LiveGenesis

/-! Forward walk of `_begin(next, oldRoot, prior, authority, acceptance)` (entry 187): the plan
hash `keccak256(abi.encode(next))`, `_era = next.era`, `_planHash = hash`, the successor
profile's admission era, the events `Reset(era, hash)` and `Configured(profile, true)`, a zeroed
key and `_root(next)`, then the call of `_install` (entry 136, taken as the hypothesis `inst`)
and the return (mirrors `Reset.beginRun`). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `LOG3` of a window inside memory. -/
theorem Reaches.log3R {fs : List SFunc} {g : SFunc} {Q : Outcome → Prop} {i sz t1 t2 t3 : B256}
    {i' sz' : Nat} (hstatic : s.isStatic = false) (hi : i.toNat = i') (hsz : sz.toNat = sz')
    (al : M.size % 32 = 0) (hin : i' + sz' ≤ M.size) (gas : gLog + gLogdata * sz' + gLogtopic * 3 ≤ G)
    (k : ∀ G', G' + (gLog + gLogdata * sz' + gLogtopic * 3) = G →
      Reaches fs s (St (b.addLog ⟨s.currentTarget, [t1, t2, t3], (M.read i' sz').1⟩) S M G') g Q) :
    Reaches fs s (St b (i :: sz :: t1 :: t2 :: t3 :: S) M G) (.next (.reg (.log 3)) g) Q :=
  Reaches.pay _ gas fun G' eq =>
    Reaches.back (fun _ r => rx_log3In hstatic hi hsz rfl al hin rfl r) (k G' eq.symm)

/-- The state after `_begin`'s first two stores (`_era = next.era`, `_planHash = hash`). -/
abbrev begun (s : Sevm) (b : Devm) : Devm :=
  afterSstore s (afterSstore s (afterSload s b (Nat.toB256 0)) (Nat.toB256 0)
    (Nat.toB256 (Edit.put 0 64 (sto b s.currentTarget 0) (cdw s 36)))) (Nat.toB256 1)
    (Nat.toB256 (Reset.planHash s))

/-- After the third store (the successor profile's admission era) and the two events, the
contract's storage is `Reset.beginWords`. -/
theorem begun_sto {l1 l2 : Log} (he : cdw s 36 < 2^64) :
    sto (((afterSstore s (afterSload s (begun s b) (Nat.toB256 (mapSlot (cdw s 100) 5)))
      (Nat.toB256 (mapSlot (cdw s 100) 5)) (Nat.toB256 (Edit.put 0 64
        (sto (begun s b) s.currentTarget (mapSlot (cdw s 100) 5)) (cdw s 36)))).addLog l1).addLog l2)
      s.currentTarget = Reset.beginWords s (sto b s.currentTarget) := by
  have one : 1 % 2^256 = 1 := by decide
  have h1 : sto (begun s b) s.currentTarget = Reset.beginBase s (sto b s.currentTarget) := by
    funext j
    simp only [begun, Reset.beginBase, sto_afterSload, sto_afterSstore, Nat.zero_mod, one, Reset.planHash,
      Nat.mod_eq_of_lt (Hk_lt _), Nat.mod_eq_of_lt (Edit.put_lt (sto_lt ..) he (by decide : 0+64 ≤ 256))]
  have hb : ∀ k, Reset.beginBase s (sto b s.currentTarget) k < 2^256 := by
    intro k
    unfold Reset.beginBase Reset.planHash
    split_ifs
    · exact Hk_lt _
    · exact Edit.put_lt (sto_lt ..) he (by decide)
    · exact sto_lt ..
  funext j
  simp only [sto_addLog]
  rw [sto_afterSstore, sto_afterSload, h1, Nat.mod_eq_of_lt (Edit.put_lt (hb _) he (by decide))]
  rfl

theorem rootFields_vals : Reset.rootFields s 0 = cdw s 100 ∧ Reset.rootFields s 32 = cdw s 132 ∧
    Reset.rootFields s 64 = 0 ∧ Reset.rootFields s 96 = 0 ∧ Reset.rootFields s 128 = 0 ∧
    Reset.rootFields s 160 = 3 := by
  simp [Reset.rootFields]

set_option hygiene false in
/-- `wrt` keeping `sz : Mw.size ≤ max M.size (f + 575)` and the plan's words. -/
macro "bgwr " i:term:max : tactic => `(tactic| (
  wrt $i
  replace sz : Mw.size ≤ max M.size (f + 575) := by omega
  clear top
  replace plan := planAt_carry plan kk (by omega)))

set_option hygiene false in
/-- `wrfpt` keeping `sz` and the plan's words. -/
macro "bgfp " v:term:max : tactic => `(tactic| (
  wrfpt $v
  replace sz : Mw.size ≤ max M.size (f + 575) := by omega
  clear top
  replace plan := planAt_carry plan kk (by omega)))

/-- A word as a number. -/
macro "bgnv" : tactic => `(tactic| first | rfl | omega | (onorm <;> omega) | onorm)

/-- A masked plan word (`uint64` era, `uint128` row) below its width. -/
macro "bgmask" : tactic => `(tactic| (onorm <;> (try simp only [and64l, and128l, mask64, mask128, Nat.reducePow]) <;>
  first | rfl | (congr 1; omega)))

/-- A word equation after normalisation, also when B256 arithmetic wraps (no `rfl` first). -/
macro "bgwrap" : tactic => `(tactic| (onorm <;> first | (congr 1; omega) |
  (apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega)))

set_option hygiene false in
/-- The packed word `put 0 64 x era` of an era store. -/
macro "bgpack" : tactic => `(tactic|
  (onorm; rw [mask64, Nat.mod_eq_of_lt he, Reset.packLow (sto_lt ..) he (by decide) Reset.clear64]))

/-- `_begin(next, oldRoot, prior, authority, acceptance)` (entry 187) with the plan at `P`,
through its call of `_install` (entry 136, the hypothesis `inst`, given the storage, codes, the
root key at `f + 352` and the memory facts at the call) and its return. -/
theorem finishBegin {acc auth prior old P f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (plan : Reset.PlanAt M P s) (lowP : 128 ≤ P) (hP : P + 128 ≤ f)
    (he : cdw s 36 < 2^64) (hr : cdw s 68 < 2^128)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 1600 ≤ L) (hf : f + 2176 ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 840)
    (inst : ∀ (c : Devm) (m : Mem) (g : Nat) (t h : B256),
      sto c s.currentTarget = Reset.beginWords s (sto b s.currentTarget) →
      (∀ z, c.getCode z = b.getCode z) → Edit.MemoryKey m (f + 352) (Reset.rootFields s) →
      Mem.Wf m → mword m 64 = Nat.toB256 (f + 544) → m.size % 32 = 0 → m.size + 1600 ≤ L →
      f + 544 ≤ m.size → 270000 + calculateMemoryGasCost L ≤ g + calculateMemoryGasCost m.size →
      Reaches prog s (St c (Nat.toB256 acc :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 old ::
        Nat.toB256 (f + 352) :: Nat.toB256 (cdw s 68) :: t :: h :: Nat.toB256 acc :: Nat.toB256 auth ::
        Nat.toB256 prior :: Nat.toB256 old :: Nat.toB256 P :: tag :: S) m g) t_284b_c136
        (Ret0 L 270000 m (h :: Nat.toB256 acc :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 old ::
          Nat.toB256 P :: tag :: S) g))
    (gas : 350000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 acc :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 old ::
      Nat.toB256 P :: tag :: S) M G) t_1abd_c187 (Ret0 L 350000 M S G) := by
  have push := fork.rules_push0
  have hM16 := hM
  replace hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have sz : M.size ≤ max M.size (f + 575) := Nat.le_max_left _ _
  have c3 : gLog + gLogdata * 0 + gLogtopic * 3 = 1500 := by decide
  have c2 : gLog + gLogdata * 32 + gLogtopic * 2 = 1381 := by decide
  unfold t_1abd_c187
  -- `abi.encode(next)` at `f + 32`, length word at `f`
  fpay 53
  fwalk 3
  rdfp
  fwalk 1
  rd (P)
  rw [plan.era]
  fwalk 9
  bgwr (f + 32)
  have v1 : mword Mw (f + 32) = Nat.toB256 (cdw s 36) := vk.trans (by bgmask)
  fpay 34
  fwalk 2
  rd (P + 32)
  rw [plan.row]
  fwalk 5
  bgwr (f + 64)
  have v2 : mword Mw (f + 64) = Nat.toB256 (cdw s 68) := vk.trans (by bgmask)
  carry v1 (f + 32)
  fpay 43
  fwalk 3
  rd (P + 64)
  rw [plan.profile]
  fwalk 7
  bgwr (f + 96)
  have v3 : mword Mw (f + 96) = Nat.toB256 (cdw s 100) := vk
  carry v1 (f + 32)
  carry v2 (f + 64)
  fpay 28
  fwalk 2
  rd (P + 96)
  rw [plan.material]
  fwalk 3
  bgwr (f + 128)
  have v4 : mword Mw (f + 128) = Nat.toB256 (cdw s 132) := vk
  carry v1 (f + 32)
  carry v2 (f + 64)
  carry v3 (f + 96)
  fpay 48
  fwalk 6
  rdfp
  fwalk 6
  bgwr (f)
  have v0 : mword Mw f = Nat.toB256 128 := vk.trans (by bgwrap)
  carry v1 (f + 32)
  carry v2 (f + 64)
  carry v3 (f + 96)
  carry v4 (f + 128)
  fpay 16
  fwalk 2
  bgfp (f + 160)
  carry v0 f
  carry v1 (f + 32)
  carry v2 (f + 64)
  carry v3 (f + 96)
  carry v4 (f + 128)
  have W : WordsAt Mw (f + 32) [cdw s 36, cdw s 68, cdw s 100, cdw s 132] := by
    refine ⟨v1, ?_, ?_, ?_, trivial⟩
    · rw [show f + 32 + 32 = f + 64 by omega]; exact v2
    · rw [show f + 32 + 32 + 32 = f + 96 by omega]; exact v3
    · rw [show f + 32 + 32 + 32 + 32 = f + 128 by omega]; exact v4
  -- the plan hash
  fpay 400
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 4
  kc (f + 32) 128 54
  have hk := kec_wordsAt _ W
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk
  have eh : Hk ([cdw s 36, cdw s 68, cdw s 100, cdw s 132].flatMap (be 32)) = Reset.planHash s := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Reset.planHash, List.append_assoc]
  rw [hk, eh]
  clear W hk eh v0 v1 v2 v3 v4
  -- `_era = next.era`
  fwalk 1
  rd (P)
  rw [plan.era]
  fwalk 2
  refine Reaches.topR (y := Nat.toB256 0) (by bgnv) ?_
  sl
  fpay 43
  fwalk 11
  refine Reaches.topR (y := Nat.toB256 0) (by bgnv) ?_
  refine Reaches.secondR (y := Nat.toB256 (Edit.put 0 64 (sto b s.currentTarget 0) (cdw s 36)))
    (by bgpack) ?_
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  -- `_planHash = hash`
  fpay 19
  fwalk 3
  refine Reaches.topR (y := Nat.toB256 1) (by bgnv) ?_
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  -- the successor profile's admission era `profiles[next.profile].admitted = era`
  fpay 25
  fwalk 3
  rd (P + 64)
  rw [plan.profile]
  fwalk 1
  bgwr (0)
  have w0 : mword Mw 0 = Nat.toB256 (cdw s 100) := vk
  fpay 19
  fwalk 3
  bgwr (32)
  have w32 : mword Mw (0 + 32) = Nat.toB256 5 := vk.trans (by wv)
  carry w0 0
  fpay 61
  fwalk 2
  kc (0) 64 42
  have hk := kec_wordsAt [cdw s 100, 5] ⟨w0, w32, trivial⟩
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk
  have em : Hk ([cdw s 100, 5].flatMap (be 32)) = mapSlot (cdw s 100) 5 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mapSlot]
  rw [hk, em]
  clear hk em w0 w32
  fwalk 1
  sl
  fpay 34
  fwalk 8
  refine Reaches.secondR (y := Nat.toB256 (Edit.put 0 64
    (sto (begun s b) s.currentTarget (mapSlot (cdw s 100) 5)) (cdw s 36))) (by bgpack) ?_
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  -- `Reset(era, hash)`
  fpay 48
  fwalk 1
  rd (P)
  fwalk 11
  refine Reaches.log3R (i' := f + 160) (sz' := 0) write (by bgnv) (by bgnv) al (by omega) (by omega)
    fun _ _ => ?_
  -- `Configured(profile, true)`
  fpay 37
  fwalk 4
  rd (P + 64)
  fwalk 1
  rdfp
  fwalk 2
  bgwr (f + 160)
  fpay 40
  fwalk 5
  rdfp
  fwalk 4
  refine Reaches.log2P (i' := f + 160) (sz' := 32) write (by bgnv) (by bgnv) al (by omega) (by omega)
    fun _ _ => ?_
  -- a zeroed key at `f + 160`
  fpay 52
  fwalk 4
  rd (P + 32)
  rw [plan.row]
  fwalk 4
  rdfp
  fwalk 4
  bgfp (f + 352)
  fpay 18
  fwalk 3
  bgwr (f + 160)
  fpay 25
  fwalk 5
  bgwr (f + 192)
  fpay 25
  fwalk 5
  bgwr (f + 224)
  fpay 25
  fwalk 5
  bgwr (f + 256)
  fpay 25
  fwalk 5
  bgwr (f + 288)
  fpay 28
  fwalk 6
  bgwr (f + 320)
  -- `_root(next)` at `f + 352`
  fpay 33
  fwalk 3
  rdfp
  fwalk 4
  bgfp (f + 544)
  fpay 25
  fwalk 3
  rd (P + 64)
  rw [plan.profile]
  fwalk 1
  bgwr (f + 352)
  have k0 : mword Mw (f + 352) = Nat.toB256 (cdw s 100) := vk
  fpay 34
  fwalk 4
  rd (P + 96)
  rw [plan.material]
  fwalk 3
  bgwr (f + 384)
  have k1 : mword Mw (f + 384) = Nat.toB256 (cdw s 132) := vk
  carry k0 (f + 352)
  fpay 27
  fwalk 6
  bgwr (f + 416)
  have k2 : mword Mw (f + 416) = Nat.toB256 0 := vk.trans (by wv)
  carry k0 (f + 352)
  carry k1 (f + 384)
  fpay 25
  fwalk 5
  bgwr (f + 448)
  have k3 : mword Mw (f + 448) = Nat.toB256 0 := vk.trans (by wv)
  carry k0 (f + 352)
  carry k1 (f + 384)
  carry k2 (f + 416)
  fpay 19
  fwalk 3
  bgwr (f + 480)
  have k4 : mword Mw (f + 480) = Nat.toB256 0 := vk.trans (by wv)
  carry k0 (f + 352)
  carry k1 (f + 384)
  carry k2 (f + 416)
  carry k3 (f + 448)
  fpay 22
  fwalk 4
  bgwr (f + 512)
  have k5 : mword Mw (f + 512) = Nat.toB256 3 := vk.trans (by wv)
  carry k0 (f + 352)
  carry k1 (f + 384)
  carry k2 (f + 416)
  carry k3 (f + 448)
  carry k4 (f + 480)
  obtain ⟨r0, r32, r64, r96, r128, r160⟩ := rootFields_vals (s := s)
  have key : Edit.MemoryKey Mw (f + 352) (Reset.rootFields s) := by
    constructor
    · rw [r0]; exact k0
    · rw [r32, Nat.add_assoc]; exact k1
    · rw [r64, Nat.add_assoc]; exact k2
    · rw [r96, Nat.add_assoc]; exact k3
    · rw [r128, Nat.add_assoc]; exact k4
    · rw [r160, Nat.add_assoc]; exact k5
  clear k0 k1 k2 k3 k4 k5 r0 r32 r64 r96 r128 r160
  -- the jump into the call of `_install`
  fpay 45
  fwalk 1
  refine Reaches.jump (g := t_1c72_c207) rfl ?_
  try unfold t_1c72_c207
  fwalk 6
  refine Reaches.callRet (j := 136) (g := t_284b_c136) rfl
    (inst _ Mw _ _ _ (begun_sto he)
      (fun _ => by simp only [Devm.addLog_getCode, afterSstore_getCode, afterSload_getCode])
      key wf fp al (by omega) (by omega) (by omega)) Ret0.ret fun D r _ => ?_
  obtain ⟨_, m4, g4, e4, af4, hg4⟩ := r
  cases e4
  have cm4 := calc_mono af4.cap
  try unfold t_08dc_c207
  fpay 31
  fwalk 7
  exact Reaches.ret ⟨_, _, _, rfl, af4.trans (by omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
