import FlatV.LiveManager
import FlatV.LiveBuiltin
import FlatV.ResetGuard

/-! `reset`'s body from `era()` to the release's digest (join 7 to 8), forward:
the era rule, a nonzero successor material, a reusable successor profile
(`_oneTime`, entry 120) and a new key. Mirrors `Reset.oneTimeRun` and `Reset.guard`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_oneTime(id)` (entry 120) returns for every id: `Profiles.builtin(id)`, then
the built-in descriptor's flag (186) or the table's flag byte (one SLOAD). The
returned word is `Reset.oneTimeRaw` (from `Reset.oneTimeRun` on the run). -/
theorem oneTime {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 576 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 4000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1a1e_c120 (Ret1 L 4000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have cl := Flat.Storage.builtinCode_lt id
  unfold t_1a1e_c120
  fpay 32
  swalk 6
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨_, eq1⟩ := builtinRun run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  rw [Nat.mod_eq_of_lt hid] at hx1
  subst hx1
  clear eq1
  try unfold t_1a29_c120
  fpay 43
  swalk 9
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · -- a table profile: the stored flag byte
    try unfold t_1a36_c120
    fpay 18
    swalk 3
    wr (0)
    fpay 16
    swalk 2
    wr (32)
    fpay 64
    swalk 2
    kc (0) 64 42
    swalk 2
    sl
    fpay 52
    swalk 3
    refine Reaches.jump (g := t_0cee_c14) rfl ?_
    try unfold t_0cee_c14
    swalk 3
    try unfold t_0cf1_c15
    swalk 5
    ret1
  · -- a built-in profile: its descriptor's flag
    try unfold t_1a4e_c120
    fpay 28
    swalk 4
    refine Reaches.callRet (j := 186) (g := t_3504_c186) rfl
      (builtinProfile_fwd fork hLb wf fp al hL hM hf lo fin (by slen) (by omega)) Ret1.ret fun D q run => ?_
    obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
    cases e2
    obtain ⟨mm2, _, r2, _, _, eq2⟩ := builtinProfileRun (n := 0) (by omega) ⟨wf, fp, lo, by omega⟩ run
    clear run
    have hx2 := (List.cons.inj (St.stack_inj eq2)).1
    have hm2 := St.memory_inj eq2
    subst hx2
    rw [← hm2] at r2
    clear eq2
    have fp2 : mword m2 64 = Nat.toB256 (f + 576) := r2.free
    have tn2 : (mword m2 64).toNat = f + 576 := by rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    have fin2 : f + 576 ≤ m2.size := by
      have h := af2.fin
      rw [tn2] at h
      exact h
    have wf := af2.wf
    have al := af2.al
    have fp := fp2
    have hM := af2.cap
    have gr2 := af2.grow
    have cm2 := calc_mono hM
    try unfold t_1a57_c120
    fpay 40
    swalk 3
    rd (f + 544)
    swalk 5
    ret1

/-- From `era()` to the release's digest: the era step, `next.material != 0`,
`!_oneTime(next.profile)` and a key different from the issuer's. -/
theorem guard {f0 f1 x y f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (guarded : Reset.Guarded s b)
    (at1 : RowAt M f0 f1 x y (rowView s b (cdw s 4))) (lo0 : 128 ≤ f0) (le : f1 ≤ f)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 1024 ≤ L) (hf : f + 1024 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 12000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.state = b.state → After L M m → f ≤ (mword m 64).toNat → (mword m 64).toNat ≤ f + 576 →
      Keeps M m f → G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 12000 →
      Reaches prog s (St a (Nat.toB256 (eraWord (sto b s.currentTarget)) :: Nat.toB256 x ::
        Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: tag :: S) m g) t_07c8_c8 P) :
    Reaches prog s (St b (Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) ::
      Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_06c8_c109 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  obtain ⟨ep1, ep2⟩ := eraWord_pos (sto b s.currentTarget)
  obtain ⟨adv, n64, dist⟩ := guarded.step
  have mat := guarded.material
  have il := rowView_id_lt s b (cdw s 4)
  have ml := Reset.material_lt s b (cdw s 4)
  have c100 := cdw_lt s 100
  have c132 := cdw_lt s 132
  have xh := at1.hi
  have yh := at1.qhi
  -- `era()`
  unfold t_06c8_c109
  fpay 27
  swalk 4
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨hx1, sb1⟩ := era_call fork run
  clear run
  subst hx1
  -- `next.era <= current`
  try unfold t_06d1_c109
  fpay 51
  swalk 12
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := 36) (by decide) n64 fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨_, eq2, _⟩ := deadlineArg run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans sb1
  rw [Nat.mod_eq_of_lt (show 36 < 2^256 by decide)] at hx2
  subst hx2
  clear eq2
  try unfold t_06eb_c109
  fpay 39
  swalk 7
  refine Reaches.branchTo_cases (g := t_071e_c7) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · bad
  -- `next.era - current > 2^32`
  try unfold t_06fd_c109
  fpay 44
  swalk 9
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := 36) (by decide) n64 fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b3, x3, g3, e3, hg3⟩ := r
  cases e3
  obtain ⟨_, eq3, _⟩ := deadlineArg run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans sb2
  rw [Nat.mod_eq_of_lt (show 36 < 2^256 by decide)] at hx3
  subst hx3
  clear eq3
  try unfold t_0711_c109
  fpay 40
  swalk 5
  try unfold t_071e_c7
  swalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  -- `next.material == 0`
  try unfold t_0755_c7
  fpay 42
  swalk 8
  refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
  swap
  · bad
  -- `_oneTime(next.profile)`
  try unfold t_0761_c7
  fpay 38
  swalk 7
  try onorm
  refine Reaches.callRet (j := 120) (g := t_1a1e_c120) rfl
    (oneTime fork c100 hLb wf fp al hL (by omega) (by omega) lo fin (by slen) (by omega)) Ret1.ret
    fun D r run => ?_
  obtain ⟨b4, x4, m3, g4, e4, af3, hg4⟩ := r
  cases e4
  obtain ⟨a4, mm4, _, fe, sa4, _, eq4, room3, flo3, fhi3, keep3⟩ :=
    Reset.oneTimeRun (n := 0) fork c100 ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hx4 := (List.cons.inj (St.stack_inj eq4)).1
  have hm4 := St.memory_inj eq4
  have sb4 : b4.state = b.state := (St.state_inj eq4).trans (sa4.trans sb3)
  have ot : Reset.oneTimeRaw (sto b3 s.currentTarget) (cdw s 100) = 0 := by
    rw [sto_state sb3]
    exact (Reset.oneTimeRaw_zero _ _).2 guarded.reusable
  rw [ot] at hx4
  subst hx4
  rw [← hm4] at room3 keep3
  clear eq4
  have fp3 : mword m3 64 = Nat.toB256 fe := room3.free
  have tn3 : (mword m3 64).toNat = fe := by rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have at3 := at1.keep lo0 (fun i a h => keep3 i a (by omega))
  have al3 := af3.al
  have gr3 := af3.grow
  have cm3 := calc_mono af3.cap
  try unfold t_076e_c7
  fpay 27
  swalk 3
  refine Reaches.branchTo_cases (g := t_0791_c8) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · bad
  -- `issuer.key.profile == next.profile`
  try unfold t_0774_c7
  fpay 55
  swalk 2
  refine Reaches.mread (i' := x) (n := _) (by onorm) rfl al3 (by omega) (by wroom) ?_
  rw [at3.ptr]
  refine Reaches.mread (i' := y) (n := _) (by onorm) rfl al3 (by omega) (by wroom) ?_
  rw [at3.id]
  swalk 8
  refine Reaches.branchTo_cases (g := t_0791_c8) rfl (fun h1 => ?_) (fun h1 => ?_)
  · -- the same profile: `issuer.key.material == next.material`
    try unfold t_0784_c7
    fpay 59
    swalk 2
    refine Reaches.mread (i' := x) (n := _) (by onorm) rfl al3 (by omega) (by wroom) ?_
    rw [at3.ptr]
    swalk 2
    refine Reaches.mread (i' := y + 32) (n := _) (by onorm; omega) rfl al3 (by omega) (by wroom) ?_
    rw [at3.material]
    swalk 5
    try unfold t_0791_c8
    swalk 3
    refine Reaches.branch_cases (fun h2 => ?_) (fun _ => ?_)
    · exfalso
      onorm at h1 h2
      rcases guarded.distinct with d | d <;> omega
    · exact k _ m3 _ sb4 af3 (by omega) (by omega) keep3 (by omega)
  · -- another profile
    try unfold t_0791_c8
    fpay 27
    swalk 3
    refine Reaches.branch_cases (fun h2 => ?_) (fun _ => ?_)
    · exact absurd h2 h1
    · exact k _ m3 _ sb4 af3 (by omega) (by omega) keep3 (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Recover
