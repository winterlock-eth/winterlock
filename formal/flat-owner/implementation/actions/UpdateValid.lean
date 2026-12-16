import FlatV.UpdateOpeningAllowed
import FlatV.EnrollmentValid
import FlatV.LiveActive

/-! Forward walks of `_oneTime(id)` (entry 120) and `_valid(next)` (entry
171, joins 45 to 51) for the proposed key at calldata offset 68. `_valid`
calls `active(next.profile)` (83), reads `next`'s fields through the
calldata readers (145, 144, 88) and `_oneTime`; every profile is covered:
a built-in one (leanSPHINCS-f, code 1, reusable; D6, code 3, one-time) and
a configured (table) one, since `active` and `_oneTime` are walked on all
their branches. The policy branch follows the flag. Storage is only read:
the returned state has the caller's world state. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open Flat.Storage (builtinCode builtinCode_lt)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with the arguments popped, the world state of `a`, memory grown below `L`, at most
`c` spent out of the potential. -/
abbrev RetS0 (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (a : Devm) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ b'.state = a.state ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetS0.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} {a : Devm} (o : Outcome)
    (h : RetS0 L c M S G a o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

theorem RetS0.ret0 {L c : Nat} {M : Mem} {S : List B256} {G : Nat} {a : Devm} {o : Outcome}
    (h : RetS0 L c M S G a o) : Ret0 L c M S G o :=
  let ⟨b', m, g, e, _, af, gas⟩ := h; ⟨b', m, g, e, af, gas⟩

/-- `_oneTime(id)` (entry 120): a built-in profile's flag from `Profiles.builtinProfile`
(two allocations), else the stored byte (scratch words and one storage read). -/
theorem oneTime_fwd {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 576 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 6000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1a1e_c120 (Ret1 L 6000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1a1e_c120
  fpay 32
  fwalk 6
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨_, _, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨g1', e1⟩ := builtinRun run
  rw [Nat.mod_eq_of_lt hid] at e1
  have hg1' := St.gas_inj e1
  rw [e1]
  clear e1 run
  have code := builtinCode_lt id
  try unfold t_1a29_c120
  fpay 43
  fwalk 9
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · -- a configured profile: the stored byte
    try unfold t_1a36_c120
    fpay 18
    fwalk 3
    wr (0)
    fpay 16
    fwalk 2
    wr (32)
    fpay 64
    fwalk 2
    kc (0) 64 42
    fwalk 2
    sl
    fpay 52
    fwalk 3
    refine Reaches.jump (g := t_0cee_c14) rfl ?_
    try unfold t_0cee_c14
    fwalk 3
    try unfold t_0cf1_c15
    fwalk 5
    ret1
  · -- a built-in profile: the flag from code
    try unfold t_1a4e_c120
    fpay 28
    fwalk 4
    refine Reaches.callRet (j := 186) (g := t_3504_c186) rfl
      (builtinProfile_fwd fork hLb wf fp al hL hM hf lo fin (by slen) (by omega)) Ret1.ret fun D q run => ?_
    obtain ⟨_, x2, m2, g2, e2, af2, hg2⟩ := q
    cases e2
    obtain ⟨m2', g2', r2, _, _, eq2⟩ :=
      builtinProfileRun (code := builtinCode id) (n := 0) (by omega) ⟨wf, fp, lo, by omega⟩ run
    rw [(List.cons.inj (St.stack_inj eq2)).1]
    rw [← St.memory_inj eq2] at r2
    clear eq2 run
    have fin2 : f + 576 ≤ m2.size := by
      have := af2.fin
      rw [show mword m2 64 = Nat.toB256 (f + 576) from r2.free, toNat_toB256',
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have cm2 := calc_mono af2.cap
    try unfold t_1a57_c120
    fpay 40
    fwalk 3
    refine Reaches.mread (i' := f + 384 + 160) (n := _) (by onorm <;> omega) rfl af2.al (by omega) (by wroom) ?_
    fwalk 5
    exact Reaches.ret ⟨_, _, _, _, rfl, af2, by omega⟩

/-- `_valid(next)` (entry 171) for the key at calldata offset 68 that `ValidEnrollment`
describes: active profile, nonzero material, rights 1 to 32, and the one-time or reusable
policy that the profile's flag selects. The world state is unchanged. -/
theorem valid_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork) (v : ValidEnrollment s b 68)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 1344 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 60000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 68 :: tag :: S) M G) t_2644_c171 (RetS0 L 60000 M S G b) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  obtain ⟨act, mat, nz, rt, kind⟩ := v
  have obl := oneTimeByte_lt s b (cdw s 68)
  unfold EnrollmentKind OneTimeEnrollment ReusableEnrollment at kind
  simp only [keyWord, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod] at act mat nz rt kind
  unfold t_2644_c171
  fpay 31
  fwalk 5
  refine Reaches.second_eq' (y := Nat.toB256 (cdw s 68)) (by onorm) ?_
  refine Reaches.callRet (j := 83) (g := t_1010_c83) rfl
    (active_fwd fork (cdw_lt _ _) hLb wf fp al hL hM (by omega) lo fin (by slen) (by omega)) Ret1.ret
    fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, m1', g1', fe1, sa1, eq1, r1, lo1, hi1, _⟩ :=
    activeRun (n := 576) fork (cdw_lt _ _) ⟨wf, fp, lo, by omega⟩ run
  clear run
  rw [(List.cons.inj (St.stack_inj eq1)).1, ite_eq_left act]
  rw [← St.memory_inj eq1] at r1
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1
  have fp1 : mword m1 64 = Nat.toB256 fe1 := r1.free
  have fin1 : fe1 ≤ m1.size := by
    have := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have cm1 := calc_mono af1.cap
  have al1 := af1.al
  try unfold t_264e_c171
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_265c_c45) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · wbkill
  try unfold t_2655_c171
  fpay 44
  fwalk 6
  try unfold t_265c_c45
  fwalk 3
  refine Reaches.branchTo_cases (g := t_2677_c46) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · wbkill
  try unfold t_2662_c45
  fpay 44
  fwalk 9
  refine Reaches.second_eq' (y := Nat.toB256 228) (by wv) ?_
  refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
    (field8_fwd (off := 228) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨_, _, g2, e2, hg2⟩ := q
  cases e2
  obtain ⟨g2', e2⟩ := field8_run (by decide) run
  have hg2' := St.gas_inj e2
  rw [e2]
  clear e2 run
  try unfold t_2672_c45
  fpay 37
  fwalk 4
  try unfold t_2677_c46
  fwalk 3
  refine Reaches.branchTo_cases (g := t_2694_c47) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · wbkill
  try unfold t_267d_c46
  fpay 47
  fwalk 10
  refine Reaches.second_eq' (y := Nat.toB256 228) (by wv) ?_
  refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
    (field8_fwd (off := 228) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨_, _, g3, e3, hg3⟩ := q
  cases e3
  obtain ⟨g3', e3⟩ := field8_run (by decide) run
  have hg3' := St.gas_inj e3
  rw [e3]
  clear e3 run
  try unfold t_268f_c46
  fpay 37
  fwalk 4
  try unfold t_2694_c47
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · wbkill
  try unfold t_26cb_c47
  fpay 31
  fwalk 5
  refine Reaches.second_eq' (y := Nat.toB256 (cdw s 68)) (by onorm) ?_
  refine Reaches.callRet (j := 120) (g := t_1a1e_c120) rfl
    (oneTime_fwd fork (cdw_lt _ _) hLb r1.wf fp1 al1 hL af1.cap (by omega) (by omega) fin1 (by slen)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b4, x4, m4, g4, e4, af4, hg4⟩ := q
  cases e4
  obtain ⟨a4, m4', g4', fe4, sa4, eq4, r4, _, _, _⟩ :=
    oneTimeRun (n := 0) fork (cdw_lt _ _) ⟨r1.wf, r1.free, by omega, by have := r1.high; omega⟩ run
  clear run
  rw [(List.cons.inj (St.stack_inj eq4)).1, oneTimeByte_state sb1]
  have sb4 : b4.state = b.state := ((St.state_inj eq4).trans sa4).trans sb1
  clear eq4
  have af := af4.trans af1.grow (Nat.le_refl _)
  have cm4 := calc_mono af4.cap
  try unfold t_26d5_c47
  fpay 27
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun h => ?_)
  · -- a one-time key
    have flag : oneTimeByte s b (cdw s 68) ≠ 0 := by
      have z := eqCheck_eq_zero h
      intro h0
      rw [h0] at z
      exact z zero_b256.symm
    obtain ⟨_, hp, hh, rt8, sp, sw⟩ := kind.resolve_right fun ⟨h0, _⟩ => flag h0
    try unfold t_26db_c47
    fpay 42
    fwalk 8
    refine Reaches.second_eq' (y := Nat.toB256 196) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 196) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g5, e5, hg5⟩ := q
    cases e5
    obtain ⟨g5', e5⟩ := field8_run (by decide) run
    have hg5' := St.gas_inj e5
    rw [e5]
    clear e5 run
    try unfold t_26ea_c47
    fpay 36
    fwalk 6
    refine Reaches.branchTo_cases (g := t_270b_c48) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_26f4_c47
    fpay 47
    fwalk 10
    refine Reaches.second_eq' (y := Nat.toB256 196) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 196) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g6, e6, hg6⟩ := q
    cases e6
    obtain ⟨g6', e6⟩ := field8_run (by decide) run
    have hg6' := St.gas_inj e6
    rw [e6]
    clear e6 run
    try unfold t_2706_c47
    fpay 37
    fwalk 4
    try unfold t_270b_c48
    fwalk 3
    refine Reaches.branchTo_cases (g := t_2729_c49) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_2711_c48
    fpay 47
    fwalk 10
    refine Reaches.second_eq' (y := Nat.toB256 228) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 228) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g7, e7, hg7⟩ := q
    cases e7
    obtain ⟨g7', e7⟩ := field8_run (by decide) run
    have hg7' := St.gas_inj e7
    rw [e7]
    clear e7 run
    try unfold t_2723_c48
    fpay 40
    fwalk 5
    try unfold t_2729_c49
    fwalk 3
    refine Reaches.branchTo_cases (g := t_2758_c50) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_272f_c49
    fpay 46
    fwalk 10
    refine Reaches.second_eq' (y := Nat.toB256 132) (by wv) ?_
    refine Reaches.callRet (j := 144) (g := t_4a43_c144) rfl
      (field160_fwd (off := 132) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g8, e8, hg8⟩ := q
    cases e8
    obtain ⟨g8', e8⟩ := field160_run (by decide) run
    have hg8' := St.gas_inj e8
    rw [e8]
    clear e8 run
    try unfold t_2740_c49
    fpay 37
    fwalk 4
    try unfold t_2758_c50
    fwalk 3
    refine Reaches.branchTo_cases (g := t_16f6_c29) rfl (fun h => ?_) (fun _ => ?_)
    · wbkill
    try unfold t_16f6_c29
    fpay 21
    fwalk 2
    exact Reaches.ret ⟨_, _, _, rfl, sb4, af, by omega⟩
  · -- a reusable key
    have flag : oneTimeByte s b (cdw s 68) = 0 := by
      have z := eqCheck_ne_zero h
      onorm at z
      omega
    obtain ⟨_, hz, sz, priv⟩ := kind.resolve_left fun ⟨h0, _⟩ => h0 flag
    have small : cdw s 228 &&& 33 ≤ 33 := Nat.and_le_right
    try unfold t_278f_c47
    fpay 43
    fwalk 9
    refine Reaches.second_eq' (y := Nat.toB256 196) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 196) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g5, e5, hg5⟩ := q
    cases e5
    obtain ⟨g5', e5⟩ := field8_run (by decide) run
    have hg5' := St.gas_inj e5
    rw [e5]
    clear e5 run
    try unfold t_279f_c47
    fpay 39
    fwalk 7
    refine Reaches.branchTo_cases (g := t_27c7_c51) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_27aa_c47
    fpay 44
    fwalk 9
    refine Reaches.second_eq' (y := Nat.toB256 164) (by wv) ?_
    refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
      (field64_fwd (off := 164) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g6, e6, hg6⟩ := q
    cases e6
    obtain ⟨g6', e6⟩ := field64_run (by decide) run
    have hg6' := St.gas_inj e6
    rw [e6]
    clear e6 run
    try unfold t_27ba_c47
    fpay 40
    fwalk 5
    try unfold t_27c7_c51
    fwalk 3
    refine Reaches.branchTo_cases (g := t_2758_c50) rfl (fun _ => ?_) (fun h => ?_)
    swap
    · wbkill
    try unfold t_27cd_c51
    fpay 47
    fwalk 10
    refine Reaches.second_eq' (y := Nat.toB256 228) (by wv) ?_
    refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
      (field8_fwd (off := 228) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
      fun D q run => ?_
    obtain ⟨_, _, g7, e7, hg7⟩ := q
    cases e7
    obtain ⟨g7', e7⟩ := field8_run (by decide) run
    have hg7' := St.gas_inj e7
    rw [e7]
    clear e7 run
    try unfold t_27df_c51
    fpay 47
    fwalk 10
    refine Reaches.branchTo_cases (g := t_2758_c50) rfl (fun h => ?_) (fun h => ?_)
    · -- MANAGE or RECOVER: no scope
      have pr : cdw s 228 &&& 33 ≠ 0 := by
        onorm at h
        simp only [mask8] at h
        omega
      have sc0 := priv pr
      try unfold t_27ed_c51
      fpay 46
      fwalk 10
      refine Reaches.second_eq' (y := Nat.toB256 132) (by wv) ?_
      refine Reaches.callRet (j := 144) (g := t_4a43_c144) rfl
        (field160_fwd (off := 132) (by onorm) (by decide) (by simp only [Nat.reducePow]; omega) fork (by slen) (by omega)) Leaf1.ret
        fun D q run => ?_
      obtain ⟨_, _, g8, e8, hg8⟩ := q
      cases e8
      obtain ⟨g8', e8⟩ := field160_run (by decide) run
      have hg8' := St.gas_inj e8
      rw [e8]
      clear e8 run
      try unfold t_27fe_c51
      fpay 33
      fwalk 5
      refine Reaches.branchTo_cases (g := t_16f6_c29) rfl (fun h => ?_) (fun _ => ?_)
      · wbkill
      try unfold t_16f6_c29
      fpay 21
      fwalk 2
      exact Reaches.ret ⟨_, _, _, rfl, sb4, af, by omega⟩
    · -- an unprivileged key
      try unfold t_2758_c50
      fpay 27
      fwalk 3
      refine Reaches.branchTo_cases (g := t_16f6_c29) rfl (fun h' => ?_) (fun _ => ?_)
      · exact absurd h' h
      try unfold t_16f6_c29
      fpay 21
      fwalk 2
      exact Reaches.ret ⟨_, _, _, rfl, sb4, af, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.oneTime_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.valid_fwd
