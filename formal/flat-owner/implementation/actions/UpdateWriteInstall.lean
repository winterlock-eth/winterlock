import FlatV.UpdateWriteEvents
import FlatV.UpdateWriteDate
import FlatV.EditRegister
import FlatV.RetireRows

/-! Forward walk of `_install(target, k, oldRoot, prior, authority, acceptance)`
(entry 136): `_advance` (133), `_domain()` (199), the context encoder (200)
and its hash, `Registration.bind` (201), `era()` (112), `_store` (202),
`Registration.date` (175, walkB's `date_fwd`), the `dated[target]` store, the
`Installed` event, the key encoder (170) and the `Written` event. The
values for the two `require(result != 0)` checks come from the backward
lemmas `Edit.advanceFields` (the advanced head's words) and `domainRun` (the
domain) applied to the constructed runs. Everything `_install` does is then
`Edit.installRun` applied to the whole run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_advance` keeps slots 0 and 1 (the head slots are apart from them) and the
code, so the plan word reads the same after it. -/
theorem planWord_advance {c b1 : Devm} {target : Nat} {fields : Nat → Nat} {h : HeadWords}
    (upd : Edit.HeadUpdate target fields h (sto b s.currentTarget) (sto c s.currentTarget))
    (apart : ∀ i, i < 2 → Apart (Edit.installHead target (sto b s.currentTarget)) i)
    (code : ∀ x, c.getCode x = b.getCode x) (sc : b1.state = c.state) :
    planWord s b1 = planWord s b := by
  have s0 := upd.other 0 (apart 0 (by decide)).1 (apart 0 (by decide)).2
  have s1 := upd.other 1 (apart 1 (by decide)).1 (apart 1 (by decide)).2
  have gm : genesisMaterial s c = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [code]
  unfold planWord
  rw [sto_state sc, genesisMaterial_state sc, s0, s1, gm]

/-- `_install(target, k, oldRoot, prior, authority, acceptance)` (entry 136)
returns. Premises: `gh` for `_head`'s genesis case, `inc` for the checked
increment, `apart` (the target group's head slots are not slots 0 and 1, so
`_advance` keeps the plan word) with `hpr` and `nzs` for `Registration.bind`'s
`require`, `nzd` for `Registration.date`'s `require`; the stamp and the date
hash are edit's, over the state `b` before the call. -/
theorem install_fwd {acceptance authority prior oldRoot ptr target f L : Nat} {fields : Nat → Nat}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (gh : GenesisHashes s b)
    (ht : target < 2^128) (lower : 128 ≤ ptr) (outside : ptr + 192 ≤ f)
    (key : Edit.MemoryKey M ptr fields) (fits : Edit.Widths fields)
    (inc : (Edit.headOf s b target).writes + 1 < 2^64)
    (apart : ∀ i, i < 2 → Apart (Edit.installHead target (sto b s.currentTarget)) i)
    (hpr : prior < 2^256)
    (nzs : Edit.installStamp s b target fields (Edit.headOf s b target) prior authority acceptance ≠ 0)
    (nzd : Edit.dateHash oldRoot (Edit.installStamp s b target fields (Edit.headOf s b target) prior authority
      acceptance) s.benvStat.time.toNat ≠ 0)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 1600 ≤ L) (hf : f + 6368 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 850)
    (gas : 270000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 acceptance :: Nat.toB256 authority :: Nat.toB256 prior ::
      Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) M G) t_284b_c136
      (Ret0 L 270000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hb := Edit.headOf_bounds s b target
  have cl1 : gLog + gLogdata * 128 + gLogtopic * 3 = 2524 := by decide
  have cl2 : gLog + gLogdata * 192 + gLogtopic * 3 = 3036 := by decide
  obtain ⟨K, hK⟩ : ∃ K, L = K + 1600 := ⟨L - 1600, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_284b_c136
  fpay 33
  fwalk 6
  -- `_advance(target, k)`
  refine Reaches.callRet (j := 133) (g := t_24f3_c133) rfl
    (advance_fwd (L := K) fork hstatic gh ht inc lower outside (by omega) wf fp al (by omega) (by omega)
      (by omega) lo fin (by slen) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨c, m1', _, hp, f1, eq1, upd, incl, log1, code1, hin, r1, l1, u1, k1⟩ :=
    Edit.advanceFields (n := 1600) fork ⟨wf, fp, lo, by unfold Edit.advanceSpace; omega⟩ ht lower outside
      key fits run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have hm1 := St.memory_inj eq1
  have sc1 : b1.state = c.state := St.state_inj eq1
  subst hx1
  rw [← hm1] at hin r1 k1
  clear eq1
  unfold Edit.advanceSpace at u1
  have pw := planWord_advance upd apart code1 sc1
  have hl1 := hin.lo
  have hh1 := hin.hi
  have wf := af1.wf
  have fp : mword m1 64 = Nat.toB256 f1 := r1.free
  have al := af1.al
  have hM1 := af1.cap
  have gr1 := af1.grow
  have hcm := calc_mono (show m1.size ≤ L by omega)
  have fin1 : f1 ≤ m1.size := by
    have h := af1.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_2856_c136
  fpay 32
  fwalk 6
  -- `_domain()`
  refine Reaches.callRet (j := 199) (g := t_391f_c199) rfl
    (domainWide_fwd fork hLb wf fp al hL (by omega) (by omega) (by omega) fin1 (by slen) (by omega)) Ret1.ret
    fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, f2, sa2, eq2, r2, l2, u2, k2⟩ :=
    domainRun (n := 1152) fork ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have hm2 := St.memory_inj eq2
  subst hx2
  rw [← hm2] at r2 k2
  clear eq2
  have H : WordsAt m2 hp [Edit.installHash target fields (Edit.headOf s b target), (Edit.headOf s b target).epoch,
      (Edit.headOf s b target).writes + 1] :=
    ⟨(k2 hp (by omega) (by omega)).trans hin.digest, (k2 (hp + 32) (by omega) (by omega)).trans hin.epoch,
      (k2 (hp + 64) (by omega) (by omega)).trans hin.writes, trivial⟩
  have wf := af2.wf
  have fp : mword m2 64 = Nat.toB256 f2 := r2.free
  have al := af2.al
  have hM := af2.cap
  have gr2 := af2.grow
  have hcm := calc_mono hM
  have fin2 : f2 ≤ m2.size := by
    have h := af2.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_2861_c136
  fpay 55
  fwalk 4
  rdfp
  fwalk 8
  -- the context encoder
  refine Reaches.callRet (j := 200) (g := t_49ec_c200) rfl
    (ctxEncAll_fwd (p := f2 + 32) (h := hp) fork (by wnorm) rfl rfl rfl ht hb.2.1 incl H (by omega) (by omega)
      hLb wf fp al hL hM (by omega) (by omega) fin2 (by slen) (by omega)) RetQ.ret fun D q _ => ?_
  obtain ⟨_, _, m3, g3, e3, hx3, top3, af3, kp3, W3, hg3⟩ := q
  cases e3
  subst hx3
  have fp := (kp3 64 (by omega)).trans fp
  have wf := af3.wf
  have al := af3.al
  have hM := af3.cap
  have gr3 := af3.grow
  have hcm := calc_mono hM
  try unfold t_2875_c136
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f2)
  have v0 : mword Mw f2 = Nat.toB256 160 := vk.trans (by wnorm)
  wkeep W3
  fpay 16
  fwalk 2
  wrfp (f2 + 192)
  carry v0 f2
  wkeep W3
  fpay 116
  fwalk 1
  rd (f2)
  rw [v0]
  fwalk 3
  kc (f2 + 32) 160 60
  have hk := kec_wordsAt _ W3
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk
  have ec : Hk ([domainWord s (planWord s b1 % 2^256), target,
      Edit.installHash target fields (Edit.headOf s b target), (Edit.headOf s b target).epoch,
      (Edit.headOf s b target).writes + 1].flatMap (be 32)) =
      Edit.contextHash (domainWord s (planWord s b1 % 2^256)) target
        (Edit.installHash target fields (Edit.headOf s b target)) (Edit.headOf s b target).epoch
        ((Edit.headOf s b target).writes + 1) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Edit.contextHash, List.append_assoc]
  rw [hk, ec]
  fwalk 6
  rdfp
  fwalk 4
  wrfpn (f2 + 288)
  fpay 19
  fwalk 3
  wr (f2 + 192)
  have Lk : WordsAt Mw (f2 + 192) [Edit.contextHash (domainWord s (planWord s b1 % 2^256)) target
      (Edit.installHash target fields (Edit.headOf s b target)) (Edit.headOf s b target).epoch
      ((Edit.headOf s b target).writes + 1)] := ⟨vk, trivial⟩
  fpay 22
  fwalk 4
  wr (f2 + 224)
  wsnoc Lk authority
  fpay 22
  fwalk 4
  wr (f2 + 256)
  wsnoc Lk acceptance
  fpay 23
  fwalk 2
  -- `Registration.bind(prior, Link(context, authority, acceptance))`
  have nzb : Edit.bindHash (Nat.toB256 prior).toNat (Edit.contextHash (domainWord s (planWord s b1 % 2^256)) target
      (Edit.installHash target fields (Edit.headOf s b target)) (Edit.headOf s b target).epoch
      ((Edit.headOf s b target).writes + 1)) authority acceptance =
      Edit.installStamp s b target fields (Edit.headOf s b target) prior authority acceptance := by
    rw [toNat_toB256', Nat.mod_eq_of_lt hpr, pw]
    rfl
  refine Reaches.callRet (j := 201) (g := t_38c9_c201) rfl
    (bind_fwd (lp := f2 + 192) fork (by wnorm) (by omega) (by omega) Lk (by rw [nzb]; exact nzs)
      hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret fun D q _ => ?_
  obtain ⟨_, _, m4, g4, e4, hx4, fp4, af4, k4, hg4⟩ := q
  cases e4
  subst hx4
  rw [nzb]
  have fp := fp4
  have wf := af4.wf
  have al := af4.al
  have hM := af4.cap
  have gr4 := af4.grow
  have hcm := calc_mono hM
  have fin4 : f2 + 480 ≤ m4.size := by
    have h := af4.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    omega
  try unfold t_28b2_c136
  fpay 42
  fwalk 9
  -- `era()`
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, g5, e5, hg5⟩ := q
  cases e5
  try unfold t_28c2_c136
  fpay 34
  fwalk 4
  rd (hp + 32)
  fwalk 1
  -- `_store(target, k, stamp, era(), h.epoch)`
  refine Reaches.callRet (j := 202) (g := t_3930_c202) rfl
    (store_fwd fork hstatic lower (by omega) hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) Ret0F.ret fun D q _ => ?_
  obtain ⟨_, m6, g6, e6, fp6, af6, hg6⟩ := q
  cases e6
  have fp := fp6
  have wf := af6.wf
  have al := af6.al
  have hM := af6.cap
  have gr6 := af6.grow
  have hcm := calc_mono hM
  have fin6 : f2 + 800 ≤ m6.size := by
    have h := af6.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    omega
  try unfold t_28cc_c136
  fpay 33
  gwalk 6
  -- `Registration.date(oldRoot, stamp, block.timestamp)`
  refine Reaches.callRet (j := 175) (g := t_22a4_c175) rfl
    (date_fwd fork nzd hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret
    fun D q _ => ?_
  obtain ⟨_, _, m7, g7, e7, hx7, fp7, af7, k7, hg7⟩ := q
  cases e7
  subst hx7
  have fp := fp7
  have wf := af7.wf
  have al := af7.al
  have hM := af7.cap
  have gr7 := af7.grow
  have hcm := calc_mono hM
  have fin7 : f2 + 960 ≤ m7.size := by
    have h := af7.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    omega
  try unfold t_28d7_c136
  fpay 28
  fwalk 7
  wr (0)
  fpay 22
  fwalk 4
  wr (32)
  fpay 73
  fwalk 4
  kc (0) 64 42
  fwalk 3
  -- `dated[target] = ...`
  refine Reaches.sstore fork hstatic (by omega) fun g8 _ _ => ?_
  fpay 22
  fwalk 1
  rdfp
  fwalk 2
  wr (f2 + 960)
  fpay 25
  fwalk 5
  wr (f2 + 992)
  fpay 22
  fwalk 4
  wr (f2 + 1024)
  fpay 21
  gwalk 4
  wr (f2 + 1056)
  fpay 52
  fwalk 9
  rdfp
  fwalk 4
  -- `emit Installed(stamp, prior, context, authority, acceptance, block.timestamp)`
  refine Reaches.log3P (i' := f2 + 960) (sz' := 128) hstatic
    (by onorm)
    (by onorm; omega) al (by omega) (by omega)
    fun g9 eq9 => ?_
  fpay 54
  fwalk 7
  rdfp
  fwalk 4
  -- the key encoder
  refine Reaches.callRet (j := 170) (g := t_46f4_c170) rfl
    (keyEnc_fwd (p := f2 + 960) fork (by wnorm) lower (by omega) (by omega) hLb wf fp al hL hM (by omega)
      (by omega) (by omega) (by slen) (by omega)) RetQ.ret fun D q _ => ?_
  obtain ⟨_, _, m10, g10, e10, hx10, top10, af10, kp10, _, hg10⟩ := q
  cases e10
  subst hx10
  have fp := (kp10 64 (by omega)).trans fp
  have wf := af10.wf
  have al := af10.al
  have hM := af10.cap
  have gr10 := af10.grow
  have hcm := calc_mono hM
  try unfold t_2989_c136
  fpay 29
  fwalk 2
  rdfp
  fwalk 4
  -- `emit Written(target, stamp, k)`
  refine Reaches.log3P (i' := f2 + 960) (sz' := 192) hstatic
    (by onorm)
    (by onorm; omega) al (by omega) (by omega)
    fun g11 eq11 => ?_
  fpay 36
  fwalk 9
  ret0

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.planWord_advance
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.install_fwd
