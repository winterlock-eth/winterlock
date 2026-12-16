import FlatV.UpdateWriteDate
import FlatV.LiveRowAt
import FlatV.EditHistoryRoot

/-! Forward walk of `historyRoot(row)` (entry 95): `era()` and `_genesisRow`
(entries 112, 174), then for an ordinary row the stored root `dated[row]`
(scratch words and one storage read); for era 1's genesis row 0 the slot-0
creation word, 0 if it is unset, else `_genesisMaterial()` (142),
`_genesis(material)` (143) and `Registration.date(0, stamp, _created)`
(175). The returned word is `Edit.historyOf s b row`, from the backward
`Edit.historyRun`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Rewrite the three words under a jump target. -/
theorem Reaches.words3_eq {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {d x y z x' y' z' : B256}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (k : Reaches fs s (St b (d :: x' :: y' :: z' :: S) M G) f P) :
    Reaches fs s (St b (d :: x :: y :: z :: S) M G) f P := by
  subst hx hy hz
  exact k

/-- A return of the word `v` in the world state of `a`, memory grown below `L`, at most `c`
spent out of the potential. -/
abbrev RetH (L c : Nat) (M : Mem) (S : List B256) (G v : Nat) (a : Devm) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (Nat.toB256 v :: S) m g) ∧ b'.state = a.state ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetH.ret {L c v : Nat} {M : Mem} {S : List B256} {G : Nat} {a : Devm} (o : Outcome)
    (h : RetH L c M S G v a o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The walk of entry 95, without the returned value. -/
theorem historyWalk {row f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (nzd : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2304 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 25000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 row :: tag :: S) M G) t_0ef4_c95 (Ret1 L 25000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_0ef4_c95
  fpay 33
  fwalk 6
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨rfl, sb1⟩ := era_call fork run
  clear run
  try unfold t_0f01_c95
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 174) (g := t_1de5_c174) rfl (genesisRow_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := q
  cases e2
  obtain ⟨rfl, sb2⟩ := genesisRow_call fork run
  clear run
  try unfold t_0f06_c95
  fpay 24
  fwalk 2
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · -- a stored root
    try unfold t_0f0b_c95
    fpay 26
    fwalk 6
    wr (0)
    fpay 16
    fwalk 2
    wr (32)
    fpay 58
    fwalk 2
    kc (0) 64 42
    sl
    fpay 21
    fwalk 1
    ret1
  · -- era 1's genesis row 0
    try unfold t_0f2e_c95
    fpay 16
    fwalk 3
    sl
    fpay 46
    fwalk 8
    refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
    · -- `_created` unset: 0
      try unfold t_0f4e_c95
      fpay 30
      fwalk 5
      ret1
    · try unfold t_0f54_c95
      fpay 30
      fwalk 5
      refine Reaches.callRet (j := 142) (g := t_13e9_c142) rfl
        (materialWide_fwd fork wf al (by omega) (by slen) (by omega)) Scr1.ret fun D q run => ?_
      obtain ⟨b4, _, m4, g4, e4, sz4, sc4, hg4⟩ := q
      cases e4
      obtain ⟨a4, m4', g4', sa4, _, eq4⟩ := genesisMaterialRun fork wf run
      clear run
      rw [(List.cons.inj (St.stack_inj eq4)).1, genesisMaterial_load, genesisMaterial_state sb2,
        genesisMaterial_state sb1]
      have st4 : b4.state = b.state :=
        (St.state_inj eq4).trans (sa4.trans ((loadState _ _ _).trans (sb2.trans sb1)))
      clear eq4
      have fp := (sc4.same 64 (by omega)).trans fp
      have wf := sc4.wf
      have al : m4.size % 32 = 0 := by rw [sz4]; exact al
      have hM : m4.size ≤ L := by rw [sz4]; exact hM
      have hcm := calc_mono hM
      have hcs := congrArg calculateMemoryGasCost sz4
      have fin4 : f ≤ m4.size := by rw [sz4]; omega
      try unfold t_0f60_c95
      fpay 22
      fwalk 2
      refine Reaches.callRet (j := 143) (g := t_1fe5_c143) rfl
        (genesis_fwd fork (genesisMaterial_lt _ _) gh.fact gh.stamp hLb wf fp al hL hM (by omega) lo fin4
          (by slen) (by omega)) Ret4.ret fun D q run => ?_
      obtain ⟨b5, x0, x1, x2, x3, m5, g5, e5, fp5, af5, hg5⟩ := q
      cases e5
      obtain ⟨_, _, _, _, _, _, _, eq5⟩ :=
        genesisRun (n := 0) (genesisMaterial_lt _ _) ⟨wf, fp, lo, by omega⟩ run
      clear run
      obtain ⟨h0, hs5⟩ := List.cons.inj (St.stack_inj eq5)
      obtain ⟨h1, hs5⟩ := List.cons.inj hs5
      obtain ⟨h2, hs5⟩ := List.cons.inj hs5
      obtain ⟨h3, -⟩ := List.cons.inj hs5
      subst h0 h1 h2 h3
      have sb5 : sto b5 s.currentTarget = sto b s.currentTarget :=
        congrFun (sto_state ((St.state_inj eq5).trans st4)) _
      clear eq5
      have wf := af5.wf
      have al := af5.al
      have hM := af5.cap
      have hcm := calc_mono hM
      have fin5 : f + 2144 ≤ m5.size := by
        have := af5.fin
        rw [fp5, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
        exact this
      try unfold t_0f65_c95
      fpay 16
      fwalk 3
      sl
      fpay 67
      fwalk 17
      refine Reaches.words3_eq (x' := Nat.toB256 (createdWord (sto b s.currentTarget)))
        (y' := Nat.toB256 (genesisStampOf s (genesisMaterial s b))) (z' := Nat.toB256 0) ?_ rfl zero_b256 ?_
      · onorm
        rw [sb5]
        unfold createdWord
        simp only [mask64, Nat.reducePow]
        congr 1
        have := sto_lt b s.currentTarget 0
        simp only [Nat.reducePow] at this
        omega
      refine Reaches.callRet (j := 175) (g := t_22a4_c175) rfl
        (dateAt_fwd fork (by unfold createdWord; simp only [Nat.reducePow]; omega) nzd hLb wf fp5 al hL hM (by omega) (by omega) fin5
          (by slen) (by omega)) RetV.ret fun D q _ => ?_
      obtain ⟨_, _, m6, g6, e6, _, fp6, af6, _, hg6⟩ := q
      cases e6
      have af : After L M m6 := (af6.trans af5.grow (Nat.le_refl _)).trans (by omega) (Nat.le_refl _)
      have cm6 := calc_mono af6.cap
      try unfold t_0cee_c14
      fpay 35
      fwalk 3
      try unfold t_0cf1_c15
      fwalk 5
      exact Reaches.ret ⟨_, _, _, _, rfl, af, by omega⟩

/-- `historyRoot(row)` (entry 95) returns `Edit.historyOf s b row` in the caller's world state.
`gh` and `nzd` are the three `require(result != 0)` checks of era 1's genesis row 0 (the
bootstrap fact, row 0's stamp, and its dated root); the ordinary path needs none of them. -/
theorem history_fwd {row f L : Nat} (fork : CoveredFork s.benvStat.fork) (hr : row < 2^256)
    (gh : GenesisHashes s b)
    (nzd : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2304 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 25000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 row :: tag :: S) M G) t_0ef4_c95
      (RetH L 25000 M S G (Edit.historyOf s b row) b) := by
  obtain ⟨o, r, run⟩ := historyWalk (row := row) fork gh nzd hLb wf fp al hL hM hf lo fin room gas
  obtain ⟨b', x, m, g, rfl, af, hg⟩ := r
  obtain ⟨a, m', g', _, sa, _, eq, _⟩ :=
    Edit.historyRun (n := 0) fork hr ⟨wf, fp, lo, by omega⟩ (SFunc.RunExact.toRun run)
  have hx := (List.cons.inj (St.stack_inj eq)).1
  subst hx
  exact ⟨_, ⟨b', m, g, rfl, (St.state_inj eq).trans sa, af, hg⟩, run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.historyWalk
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.history_fwd
