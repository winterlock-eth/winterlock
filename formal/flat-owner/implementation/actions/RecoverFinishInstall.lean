import FlatV.RecoverFinish
import FlatV.RecoverFinishBegin
import FlatV.RecoverSuccessInputs
import FlatV.UpdateHistory
import FlatV.UpdateWriteInstall
import FlatV.ResetFacts
import FlatV.ResetBegin
import FlatV.DigestProof

/-! The end of `reset`'s body after both verifier calls, forward (entry 124 from t_0881_c124):
the plan copied again, `historyRoot(signer)`, `fact(Release, issuer.key.profile)` and
`fact(Acceptance, next.profile)`, `_begin` with `_install` of the successor's root key, and the
final `_manager(next.row)` on the state `_install` leaves. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem Installed.code {c u : Devm} {target old prior auth acc : Nat} {fields : Nat → Nat}
    (inst : Edit.Installed s c u target fields old prior auth acc) : ∀ x, u.getCode x = c.getCode x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cu, _⟩ := inst
  exact cu

/-- `_install(next.row, root, historyRoot(signer), issuer.stamp, releaseFact, acceptFact)` after
`_begin`'s writes: update's `install_fwd` with its premises from the inputs. -/
theorem finishInstall {a c : Devm} {m : Mem} {g ptr fe L : Nat} {T : List B256}
    (fork : CoveredFork s.benvStat.fork) (p : Prepared s b) (obs : Reset.Observed b a)
    (sc : sto c s.currentTarget = Reset.beginWords s (sto a s.currentTarget))
    (cc : ∀ z, c.getCode z = a.getCode z)
    (lower : 128 ≤ ptr) (outside : ptr + 192 ≤ fe) (key : Edit.MemoryKey m ptr (Reset.rootFields s))
    (hLb : L ≤ 2^32) (wf : Mem.Wf m) (fp : mword m 64 = Nat.toB256 fe) (al : m.size % 32 = 0)
    (hL : L % 32 = 0) (hM : m.size + 1600 ≤ L) (hf : fe + 6368 ≤ L) (lo : 128 ≤ fe) (fin : fe ≤ m.size)
    (room : T.length ≤ 850)
    (gas : 270000 + calculateMemoryGasCost L ≤ g + calculateMemoryGasCost m.size) :
    Reaches prog s (St c (Nat.toB256 (Edit.factHash 4 (cdw s 100)) ::
      Nat.toB256 (Edit.factHash 3 (rowView s b (cdw s 4)).id) :: Nat.toB256 (rowView s b (cdw s 4)).stamp ::
      Nat.toB256 (Edit.historyOf s a (cdw s 4)) :: Nat.toB256 ptr :: Nat.toB256 (cdw s 68) :: tag :: T) m g)
      t_284b_c136 (Ret0 L 270000 m T g) := by
  have sa : sto a s.currentTarget = sto b s.currentTarget := by rw [obs_sto obs]
  have gc : GenesisHashes s c :=
    genesisHashes_code p.genesis p.self (fun z hz => (cc z).trans (obs.2 z hz))
  have stamp := begunStamp p sa sc
  refine Update.install_fwd fork p.write gc p.shape.row lower outside key Reset.rootWidths
    (by rw [begunHead p sa sc]; decide) (begunApart p sa sc) (rowView_stamp_lt s b _)
    (by rw [stamp]; exact p.stamp)
    (by rw [stamp, Reset.historyOf_observed obs p.self]; exact p.date)
    hLb wf fp al hL hM hf lo fin room gas


/-- From the acceptance's end to the return of entry 124: the plan copied again (123),
`historyRoot(signer)` (95), the two facts (135), `_begin` (187) with `_install` (136), and the final
manager check. The state at the start has the entry's storage and nonempty code. -/
theorem facts {a : Devm} {E x f0 f1 y f L : Nat} (fork : CoveredFork s.benvStat.fork) (p : Prepared s b)
    (obs : Reset.Observed b a)
    (at1 : RowAt M f0 f1 x y (rowView s b (cdw s 4))) (lo0 : 128 ≤ f0) (le : f1 ≤ f)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 16384 ≤ L) (hf : f + 32768 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 500000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St a (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) ::
      Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0881_c124 (Ret0 L 500000 M S G) := by
  have push := fork.rules_push0
  have sh := p.shape
  have dsz := sh.size
  have hd := sh.head
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  obtain ⟨L1, hL1⟩ : ∃ L1, L = L1 + 16384 := ⟨L - 16384, by omega⟩
  subst hL1
  have cL1 := calc_mono (show L1 ≤ L1 + 16384 by omega)
  have cL2 := calc_mono (show L1 + 8192 ≤ L1 + 16384 by omega)
  have hcm := calc_mono (show M.size ≤ L1 by omega)
  -- the plan copied to `f`
  unfold t_0881_c124
  fpay 48
  cwalk 11
  refine Reaches.callRet (j := 123) (g := t_446b_c123) rfl
    (copy (L := L1) fork sh (by wv) (by omega) wf fp al (by omega) (by omega) (by omega) lo fin (by slen)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨m1, g1, rfl, room1, keep1, plan1, he, hr⟩ := Reset.planCopy (n := 0) ⟨wf, fp, lo, by omega⟩ run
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
  have cap1 := af1.cap
  have gr1 := af1.grow
  have hcm1 := calc_mono cap1
  -- `historyRoot(signer)`
  try unfold t_0893_c124
  fpay 28
  swalk 4
  refine Reaches.callRet (j := 95) (g := t_0ef4_c95) rfl
    (Update.history_fwd (row := cdw s 4) (L := L1) fork (cdw_lt s 4) (genesisHashes_code p.genesis p.self obs.2)
      (by rw [obs_genesis obs p.self, obs_sto obs]; exact p.history) (by omega) room1.wf fp1 af1.al (by omega)
      cap1 (by omega) (by omega) fin1 (by slen) (by omega)) Update.RetH.ret fun D q run => ?_
  obtain ⟨a2, m2, g2, fe2, sa2, -, rfl, room2, flo2, fhi2, keep2⟩ :=
    Edit.historyRun (n := 0) fork (cdw_lt s 4) ⟨room1.wf, fp1, by omega, by omega⟩ run
  clear run
  obtain ⟨_, m2', g2', e2, -, af2, hg2⟩ := q
  have e2' := Outcome.returned_inj e2
  have hm2 := St.memory_inj e2'
  have hg2e := St.gas_inj e2'
  subst hm2 hg2e
  clear e2 e2'
  have fp2 : mword m2 64 = Nat.toB256 fe2 := room2.free
  have fin2 : fe2 ≤ m2.size := by
    have := af2.fin
    rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by have := af2.cap; omega)] at this
    exact this
  have cap2 := af2.cap
  have gr2 := af2.grow
  have hcm2 := calc_mono cap2
  have at2 := (at1.keep lo0 (fun i a h => keep1 i a (by omega))).keep lo0 (fun i a h => keep2 i a (by omega))
  have plan2 := plan1.keep lo (fun i a h => keep2 i a (by omega))
  have wf := af2.wf
  have al := af2.al
  have hM : m2.size ≤ L1 := cap2
  -- the issuer's stamp, key pointer and profile
  try unfold t_089c_c124
  fpay 55
  swalk 4
  rd (x + 32)
  rw [at2.stamp]
  swalk 1
  rd (x)
  rw [at2.ptr]
  rd (y)
  rw [at2.id]
  swalk 5
  try onorm
  -- `Registration.fact(Release, issuer.key.profile)`
  refine Reaches.callRet (j := 135) (g := t_1a62_c135) rfl
    (fact_fwd (L := L1) fork (by decide)
      (by simp only [toNat_toB256', Nat.mod_eq_of_lt (rowView_id_lt s b (cdw s 4))]
          exact p.releaseFact)
      (by omega) wf fp2 al (by omega) hM (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret
    fun D q run => ?_
  obtain ⟨m3, g3, rfl, room3, keep3, -⟩ := Edit.grant (n := 0) ⟨wf, fp2, by omega, by omega⟩ run
  clear run
  obtain ⟨_, _, m3', g3', e3, -, -, af3, -, hg3⟩ := q
  have e3' := Outcome.returned_inj e3
  have hm3 := St.memory_inj e3'
  have hg3e := St.gas_inj e3'
  subst hm3 hg3e
  clear e3 e3'
  have fp3 : mword m3 64 = Nat.toB256 (fe2 + 128) := room3.free
  have fin3 : fe2 + 128 ≤ m3.size := by
    have := af3.fin
    rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by have := af3.cap; omega)] at this
    exact this
  have cap3 := af3.cap
  have gr3 := af3.grow
  have hcm3 := calc_mono cap3
  have plan3 := plan2.keep lo (fun i a h => keep3 i a (by omega))
  -- `Registration.fact(Acceptance, next.profile)`
  try unfold t_08b0_c124
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 135) (g := t_1a62_c135) rfl
    (fact_fwd (L := L1) fork (by decide)
      (by simp only [toNat_toB256', Nat.mod_eq_of_lt (cdw_lt s 100)]
          exact p.acceptFact)
      (by omega) af3.wf fp3 af3.al (by omega) cap3 (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret
    fun D q run => ?_
  obtain ⟨m4, g4, rfl, room4, keep4, -⟩ := Edit.grant (n := 0) ⟨af3.wf, fp3, by omega, by omega⟩ run
  clear run
  obtain ⟨_, _, m4', g4', e4, -, -, af4, -, hg4⟩ := q
  have e4' := Outcome.returned_inj e4
  have hm4 := St.memory_inj e4'
  have hg4e := St.gas_inj e4'
  subst hm4 hg4e
  clear e4 e4'
  have fp4 : mword m4 64 = Nat.toB256 (fe2 + 256) := room4.free
  have fin4 : fe2 + 256 ≤ m4.size := by
    have := af4.fin
    rw [fp4, toNat_toB256', Nat.mod_eq_of_lt (by have := af4.cap; omega)] at this
    exact this
  have cap4 := af4.cap
  have gr4 := af4.grow
  have hcm4 := calc_mono cap4
  have plan4 := plan3.keep lo (fun i a h => keep4 i a (by omega))
  have obs2 : Reset.Observed b a2 := Observed.ofState obs sa2
  -- `_begin` with `_install`
  try unfold t_08bf_c124
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 187) (g := t_1abd_c187) rfl
    (finishBegin (L := L1 + 8192) fork p.write plan4 lo (by omega) he hr (by omega) af4.wf fp4 af4.al (by omega)
      (by omega) (by omega) fin4 (by slen)
      (fun c m g t h sc cc key wfm fpm alm hMm finm gasm =>
        finishInstall (tag := t) (a := a) fork p obs (by rw [sc, sto_state sa2])
          (fun z => (cc z).trans (code_eq_of_state sa2 z)) (by omega) (by omega) key (by omega) wfm fpm alm
          (by omega) hMm (by omega) (by omega) finm (by slen) gasm)
      (by omega)) Ret0.ret fun D q run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := q
  cases e5
  obtain ⟨c, u, mm, gg, fe5, sc, -, cc, inst, eq5, room5, flo5, fhi5, keep5⟩ :=
    Reset.beginRun (n := 0) fork ⟨af4.wf, fp4, by omega, by unfold Reset.beginSpace Edit.installSpace Edit.advanceSpace; omega⟩
      plan4 lo (by omega) he hr run
  clear run
  unfold Reset.beginSpace Edit.installSpace Edit.advanceSpace at fhi5
  have sb5 : b5.state = u.state := St.state_inj eq5
  have hm5 := St.memory_inj eq5
  rw [← hm5] at room5 keep5
  clear eq5
  have fp5 : mword m5 64 = Nat.toB256 fe5 := room5.free
  have cap5 := af5.cap
  have gr5 := af5.grow
  have hcm5 := calc_mono cap5
  have fin5 : fe5 ≤ m5.size := by
    have := af5.fin
    rw [fp5, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have sa : sto a2 s.currentTarget = sto b s.currentTarget := by rw [obs_sto obs2]
  have code : ∀ z, (b.getCode z).toList ≠ [] → u.getCode z = b.getCode z := fun z hz =>
    ((Installed.code inst z).trans (cc z)).trans (obs2.2 z hz)
  have mgr : Manager s u (Nat.toB256 (cdw s 68)) :=
    installedManager p sa sc inst ((extHash_code (code _ p.verifier) p.verifier).trans p.nextPinned)
  -- `_manager(next.row)` and the return
  refine Reaches.mono (finish fork hr ((genesisHashes_code p.genesis p.self code).state sb5)
    ((Manager.state sb5 _).mpr mgr) (by omega) af5.wf fp5 af5.al (by omega) (by omega) (by omega) room5.low
    (by omega) (by slen) (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6.trans (by omega) (le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
