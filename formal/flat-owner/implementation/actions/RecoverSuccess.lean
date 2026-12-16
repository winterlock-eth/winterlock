import FlatV.RecoverEntryIssuer
import FlatV.RecoverEntryGuard
import FlatV.RecoverEntryAccept
import FlatV.RecoverFinishInstall
import FlatV.ResetProof

/-! A `reset` call with valid inputs and enough gas succeeds: the issuer's release and the
successor's acceptance are each a `VerifyWalk` premise (built-in leanSPHINCS-f, original
leanSPHINCS, D6 or a configured adapter), and the successor's profile is built in. The walk is
forward over the compiled body; the effect and the checks are the backward results of
`Reset.reset` and `Reset.effect` on the execution it yields. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `reset`'s body (entry 109) from the entry memory: the issuer's checks, the guard, the
release, the plan copy and the successor's root key, the acceptance, the facts, `_begin` with
`_install`, and the final manager check. -/
theorem body {b0 : Devm} (p : Prepared s b) (sb : b0.state = b.state) (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (sz : 96 ≤ M.size)
    (hMs : M.size ≤ 128) (room : S.length ≤ 2) (gas : 7300000 ≤ G) :
    Reaches prog s (St b0 (Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) ::
      Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0682_c109 (Ret0 143360 7300000 M S G) := by
  have sh := p.shape
  have hcm := calc_mono hMs
  have k1 : calculateMemoryGasCost 12288 ≤ 2000 := by decide
  have k2 : calculateMemoryGasCost 13312 ≤ 2000 := by decide
  have k3 : calculateMemoryGasCost 61440 ≤ 16000 := by decide
  have k4 : calculateMemoryGasCost 62464 ≤ 16000 := by decide
  have k5 : calculateMemoryGasCost 109568 ≤ 40000 := by decide
  have k6 : calculateMemoryGasCost 143360 ≤ 53000 := by decide
  -- the issuer's row, the two deadlines and the issuer's power
  refine issuer (L := 12288) fork sh (p.genesis.state sb) p.releaseOpen p.acceptOpen
    ((Reset.Power.state sb).mpr p.power) (by decide) wf fp al (by decide) (by omega) (by decide) (by decide) sz
    (by slen) (by omega) ?_
  intro a1 m1 g1 x y f1 sa1 af1 at1 lo1 _ keep1 hg1
  have s1 : a1.state = b.state := sa1.trans sb
  rw [rowView_state sb] at at1
  obtain ⟨f2, hf2⟩ : ∃ f2, (mword m1 64).toNat = f2 := ⟨_, rfl⟩
  have fp2 : mword m1 64 = Nat.toB256 f2 := by rw [← hf2]; exact af1.fp
  have lo2 : 128 ≤ f2 := hf2 ▸ af1.lo
  have fin2 : f2 ≤ m1.size := hf2 ▸ af1.fin
  have cap1 := af1.cap
  have gr1 := af1.grow
  have cm1 := calc_mono cap1
  rw [hf2] at lo1
  -- the era step, the successor's material, reusability and distinctness
  refine guard (L := 13312) fork ((Reset.Guarded.state s1).mpr p.guarded) (by rw [rowView_state s1]; exact at1)
    (le_refl _) lo1 (by decide) af1.wf fp2 af1.al (by decide) (by omega) (by omega) lo2 fin2 (by slen)
    (by omega) ?_
  intro a2 m2 g2 sa2 af2 lo2' _ keep2 hg2
  have s2 : a2.state = b.state := sa2.trans s1
  obtain ⟨f3, hf3⟩ : ∃ f3, (mword m2 64).toNat = f3 := ⟨_, rfl⟩
  have fp3 : mword m2 64 = Nat.toB256 f3 := by rw [← hf3]; exact af2.fp
  have lo3 : 128 ≤ f3 := hf3 ▸ af2.lo
  have fin3 : f3 ≤ m2.size := hf3 ▸ af2.fin
  have cap2 := af2.cap
  have gr2 := af2.grow
  have cm2 := calc_mono cap2
  rw [hf3] at lo2'
  have at2 := at1.keep (le_refl _) (fun i a h => keep2 i a (by omega))
  -- the release
  refine release (L := 61440) fork sh (p.genesis.state s2)
    (by rw [rowView_state s2]; exact at2) (le_refl _) (by omega)
    (by rw [rowView_state s2, Reset.resetHash_state s2]; exact p.release.mono (Preserves.of_state s2))
    (by decide) af2.wf fp3 af2.al (by decide) (by omega) (by omega) lo3 fin3 (by slen) (by omega) ?_
  intro a3 m3 g3 st3 code3 af3 keep3 lo3' hg3
  have obs3 : Reset.Observed b a3 :=
    ⟨st3.trans (fromState s2), fun z hz => (code3 z (by rw [getCode_of_state s2]; exact hz)).trans
      (getCode_of_state s2 z)⟩
  obtain ⟨f4, hf4⟩ : ∃ f4, (mword m3 64).toNat = f4 := ⟨_, rfl⟩
  have fp4 : mword m3 64 = Nat.toB256 f4 := by rw [← hf4]; exact af3.fp
  have lo4 : 128 ≤ f4 := hf4 ▸ af3.lo
  have fin4 : f4 ≤ m3.size := hf4 ▸ af3.fin
  have cap3 := af3.cap
  have gr3 := af3.grow
  have cm3 := calc_mono cap3
  rw [hf4] at lo3'
  have at3 := at2.keep (le_refl _) (fun i a h => keep3 i a (by omega))
  -- the plan copy, a zeroed key and the successor's root key
  refine root (L := 62464) fork sh (by decide) af3.wf fp4 af3.al (by decide) (by omega) (by omega) lo4 fin4
    (by slen) (by omega) ?_
  intro m4 g4 af4 keep4 _ root4 fp5 hg4
  have fin5 : f4 + 512 ≤ m4.size := by
    have h := af4.fin
    rw [fp5, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have cap4 := af4.cap
  have gr4 := af4.grow
  have cm4 := calc_mono cap4
  have at4 := at3.keep (le_refl _) (fun i a h => keep4 i a (by omega))
  -- the acceptance, on the state the release's verifier left
  refine accept (L := 109568) fork sh (genesisHashes_code p.genesis p.self obs3.2)
    root4 (by omega) (by omega)
    (by rw [obs_resetHash obs3 p.self]; exact p.acceptance.mono ⟨fun z => congrFun obs3.1 z, obs3.2⟩)
    (by decide) af4.wf fp5 af4.al (by decide) (by omega) (by omega) (by omega) fin5 (by slen) (by omega) ?_
  intro a5 m5 g5 st5 code5 af5 keep5 lo5' hg5
  have obs5 : Reset.Observed b a5 := Observed.trans' obs3 ⟨st5, code5⟩
  obtain ⟨f6, hf6⟩ : ∃ f6, (mword m5 64).toNat = f6 := ⟨_, rfl⟩
  have fp6 : mword m5 64 = Nat.toB256 f6 := by rw [← hf6]; exact af5.fp
  have lo6 : 128 ≤ f6 := hf6 ▸ af5.lo
  have fin6 : f6 ≤ m5.size := hf6 ▸ af5.fin
  have cap5 := af5.cap
  have gr5 := af5.grow
  have cm5 := calc_mono cap5
  rw [hf6] at lo5'
  have at5 := at4.keep (le_refl _) (fun i a h => keep5 i a (by omega))
  -- the facts, `_begin` with `_install`, and the final manager check
  refine Reaches.mono (facts (L := 143360) fork p obs5 at5 (le_refl _) (by omega) (by decide) af5.wf fp6 af5.al
    (by decide) (by omega) (by omega) lo6 fin6 (by slen) (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6.trans (by omega) (le_refl _), by omega⟩

/-- Entry 233 (`reset`): calldata decoding (108), the body (109), `STOP`. -/
theorem entry (fork : CoveredFork s.benvStat.fork) (p : Prepared s b) (gas : 7360000 ≤ G) :
    Reaches prog s (St b [Nat.toB256 Reset.selector] startMem G) t_0233_c233 (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  have sh := p.shape
  have dsz := sh.size
  have hsz := startSize
  unfold t_0233_c233
  fpay 33
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 108) (g := t_3dd9_c108) rfl (decode sh fork (by simp) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b1, X1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -, -, -⟩ := Reset.decode run
  have hX := St.stack_inj eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  clear eq1 run
  rw [hX]
  clear hX
  try unfold t_0241_c233
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 109) (g := t_0682_c109) rfl
    (body p sb1 fork startRoom.wf startRoom.free (by omega) (by omega) (by omega) (by simp)
      (by omega)) Ret0.ret fun D r _ => ?_
  obtain ⟨b2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  have k6 : calculateMemoryGasCost 143360 ≤ 53000 := by decide
  try unfold t_0231_c233
  fpay 11
  swalk 1
  exact ⟨_, ⟨_, rfl⟩, rx_stop⟩

/-- A `reset` call with valid inputs and enough gas succeeds, with the
compiled checks (`Reset.Authorized`), both facts nonzero, the writes (`Reset.Applied`), their
effect on storage and logs (`Reset.Effect`) and a manager at `next.row`; its result is unique. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Reset.selector)
    (p : Prepared s b) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Reset.Authorized s b ∧
      Edit.factHash 3 (rowView s b (cdw s 4)).id ≠ 0 ∧ Edit.factHash 4 (cdw s 100) ≠ 0 ∧
      Reset.Applied s b post ∧ Reset.Effect s b post ∧ Manager s post (Nat.toB256 (cdw s 68)) ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  have sh := p.shape
  have hd := sh.head
  have dsz := sh.size
  obtain ⟨o, ⟨D, rfl⟩, run⟩ := entry (G := b.gasLeft - (112 + 74)) fork p (by omega)
  obtain ⟨post, ⟨ex⟩, unique⟩ := Live.succeeds (k := 233) (c := 112) (f := t_0233_c233)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ⟨D, run⟩
  obtain ⟨auth, rel, acc, applied, mgr⟩ := Reset.reset image fresh fork sel ex
  exact ⟨post, ⟨ex⟩, auth, rel, acc, applied, Reset.effect auth applied p.separated p.blank, mgr, unique⟩

/-- The default path: both keys in the built-in leanSPHINCS-f. -/
theorem succeeds_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Reset.selector)
    (p : PreparedLsf s b) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Reset.Authorized s b ∧
      Edit.factHash 3 (rowView s b (cdw s 4)).id ≠ 0 ∧ Edit.factHash 4 (cdw s 100) ≠ 0 ∧
      Reset.Applied s b post ∧ Reset.Effect s b post ∧ Manager s post (Nat.toB256 (cdw s 68)) ∧
      ∀ out, Exec 0 s b out → out = .ok post :=
  succeeds image fresh fork value sel (p.prepared fork) gas

end Blanc.Lift.FlatSafeOwner.Live.Recover
