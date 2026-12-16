import FlatV.LiveLoad
import FlatV.LiveGenesisWalk
import FlatV.RowLookup

/-! Forward walk of `rowAt(row)` (entry 100): the Row struct is allocated,
`era()` and `_genesisRow` run; for a stored row `_load` reads the stored
words, for era 1's genesis row 0 of a created member `_genesisMaterial()`
and `_genesis(material)` (entry 143) compute the built-in row, and the
freshness test (entries 12 to 15) keeps the row or allocates a blank one. -/
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem era_call {b1 : Devm} {x1 : B256} {M1 : Mem} {g1 : Nat} (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_03e4_c112 (.returned (St b1 (x1 :: S) M1 g1))) :
    x1 = Nat.toB256 (eraWord (sto b s.currentTarget)) ∧ b1.state = b.state := by
  obtain ⟨a, g, sa, e⟩ := eraRun fork run
  exact ⟨(List.cons.inj (St.stack_inj e)).1, (St.state_inj e).trans sa⟩

theorem genesisRow_call {e z : Nat} {b1 : Devm} {x1 : B256} {M1 : Mem} {g1 : Nat}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 e :: Nat.toB256 z :: tag :: S) M G) t_1de5_c174
      (.returned (St b1 (x1 :: S) M1 g1))) :
    x1 = Nat.toB256 (if genesisFlag (sto b s.currentTarget) z e then 1 else 0) ∧ b1.state = b.state := by
  obtain ⟨a, g, sa, eq⟩ := genesisRowRun fork run
  exact ⟨(List.cons.inj (St.stack_inj eq)).1, (St.state_inj eq).trans sa⟩

/-- Entry 13 on: keep the row, or allocate a blank one at the free pointer. -/
private theorem keepOrBlank {w e z : B256} {xn q L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 q) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + 320 ≤ L) (qin : q ≤ M.size) (lo : 128 ≤ q) (room : S.length ≤ 1000)
    (gas : 700 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (w :: e :: Nat.toB256 xn :: z :: tag :: S) M G) t_0c99_c13 (Ret1 L 700 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_0c99_c13
  fpay 27
  fwalk 3
  refine Reaches.branchTo_cases (g := t_0cf1_c15) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_0c9f_c13
    fpay 31
    fwalk 2
    rdfp
    fwalk 4
    wrfp (q + 320)
    fpay 27
    fwalk 6
    wr (q + 128)
    fpay 25
    fwalk 5
    wr (q + 160)
    fpay 25
    fwalk 5
    wr (q + 192)
    fpay 25
    fwalk 5
    wr (q + 224)
    fpay 25
    fwalk 5
    wr (q + 256)
    fpay 25
    fwalk 5
    wr (q + 288)
    fpay 13
    fwalk 1
    wr (q)
    fpay 25
    fwalk 5
    wr (q + 32)
    fpay 25
    fwalk 5
    wr (q + 64)
    fpay 28
    fwalk 6
    wr (q + 96)
    unfold t_0cee_c14
    fpay 35
    fwalk 3
    unfold t_0cf1_c15
    fwalk 5
    ret1
  · unfold t_0cf1_c15
    fpay 29
    fwalk 5
    ret1

/-- The freshness test at the end of `rowAt` (entry 12 on). -/
theorem freshTail_fwd {e z : B256} {xn q L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 q) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + 320 ≤ L) (qin : q ≤ M.size) (hx : xn + 128 ≤ M.size) (lo : 128 ≤ q)
    (room : S.length ≤ 990) (gas : 3500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (e :: Nat.toB256 xn :: z :: tag :: S) M G) t_0c3f_c12 (Ret1 L 3500 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_0c3f_c12
  fpay 60
  fwalk 7
  rd (xn + 64)
  fwalk 6
  refine Reaches.branchTo_cases (g := t_0c99_c13) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_0c61_c12
    fpay 32
    fwalk 8
    wr (0)
    fpay 22
    fwalk 4
    wr (32)
    fpay 79
    fwalk 3
    kc (0) 64 42
    fwalk 6
    wr (0)
    fpay 16
    fwalk 2
    wr (32)
    fpay 61
    fwalk 1
    kc (0) 64 42
    fwalk 2
    sl
    fpay 57
    fwalk 3
    rd (xn + 96)
    fwalk 6
    refine Reaches.mono (keepOrBlank fork hLb wf fp al hL hM hq (by omega) lo (by omega) (by omega))
      fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
  · exact Reaches.mono (keepOrBlank fork hLb wf fp al hL hM hq qin lo (by omega) (by omega))
      fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)

/-- What creation proves about era 1's genesis row 0: `_genesis` passes both
`require(result != 0)` checks of `Registration`, for the bootstrap fact
(role 0 over the built-in leanSPHINCS-f profile) and for row 0's stamp. -/
structure GenesisHashes (s : Sevm) (b : Devm) : Prop where
  fact : Edit.factHash 0 Flat.Storage.lsfId ≠ 0
  stamp : genesisStampOf s (genesisMaterial s b) ≠ 0

theorem GenesisHashes.state {a : Devm} (gh : GenesisHashes s b) (h : a.state = b.state) :
    GenesisHashes s a :=
  ⟨gh.fact, by rw [genesisMaterial_state h]; exact gh.stamp⟩

/-- `rowAt(row)` (entry 100), for any row: a stored row, era 1's genesis row
0 of a created member (computed by `_genesis`), or of a member whose
creation word is zero (blank). -/
theorem rowAt_fwd {z f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32) (hz : z < 2^128)
    (gh : GenesisHashes s b)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 3456 ≤ L) (lo : 128 ≤ f) (room : S.length ≤ 890) (sz : 96 ≤ M.size)
    (gas : 25000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0aa9_c100 (Ret1 L 25000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_0aa9_c100
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 320)
  fpay 27
  fwalk 6
  wr (f + 128)
  fpay 25
  fwalk 5
  wr (f + 160)
  fpay 25
  fwalk 5
  wr (f + 192)
  fpay 25
  fwalk 5
  wr (f + 224)
  fpay 25
  fwalk 5
  wr (f + 256)
  fpay 25
  fwalk 5
  wr (f + 288)
  fpay 13
  fwalk 1
  wr (f)
  fpay 25
  fwalk 5
  wr (f + 32)
  fpay 25
  fwalk 5
  wr (f + 64)
  fpay 25
  fwalk 5
  wr (f + 96)
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl
    (era_fwd fork (by simp only [List.length_set, List.length_cons]; omega) (by omega)) Leaf1.ret fun D q run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨rfl, sb1⟩ := era_call fork run
  clear run
  unfold t_0b00_c100
  fpay 36
  fwalk 7
  try simp only [List.set]
  refine Reaches.callRet (j := 174) (g := t_1de5_c174) rfl
    (genesisRow_fwd fork (by simp only [List.length_set, List.length_cons]; omega) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := q
  cases e2
  obtain ⟨rfl, sb2⟩ := genesisRow_call fork run
  clear run
  unfold t_0b0c_c100
  fpay 24
  fwalk 2
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · -- a stored row
    unfold t_0b11_c100
    fpay 27
    fwalk 3
    try simp only [List.set]
    refine Reaches.callRet (j := 177) (g := t_1e38_c177) rfl
      (load_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by simp only [List.length_cons]; omega)
        (by omega) (by omega)) Ret1.ret fun D q run => ?_
    obtain ⟨b3, x3, m3, g3, e3, af3, gas3⟩ := q
    have al3 := af3.al
    have hM3 := af3.cap
    have fpin3 := af3.fin
    have grow3 := af3.grow
    cases e3
    obtain ⟨a3, g3', m3', sa3, eq3, at3, room3, keep3⟩ :=
      loadRun (n := 320) fork ⟨wf, fp, by omega, by omega⟩ run
    clear run
    have hx3 := (List.cons.inj (St.stack_inj eq3)).1
    have hm3 := St.memory_inj eq3
    subst hx3 hm3
    have wf3 := af3.wf
    have fp3 : mword m3 64 = Nat.toB256 (f + 832) := room3.free.trans (congrArg Nat.toB256 (by omega))
    have q3 : f + 832 ≤ m3.size := by rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at fpin3; exact fpin3
    have cm3 := calc_mono hM3
    unfold t_0b19_c100
    fpay 77
    fwalk 4
    refine Reaches.jump (g := t_0c3f_c12) rfl ?_
    try simp only [List.set]
    refine Reaches.mono (freshTail_fwd fork hLb wf3 fp3 al3 hL hM3 (by omega) q3 (by omega) (by omega)
      (by omega) ?_) fun o h => Ret1.from h (by omega) ?_ (by decide) (Nat.le_refl _)
    all_goals omega
  · -- era 1's genesis row 0
    try unfold t_0b20_c100
    fpay 13
    fwalk 2
    sl
    fpay 43
    fwalk 7
    refine Reaches.branchTo_cases (g := t_0c3f_c12) rfl (fun _ => ?_) (fun _ => ?_)
    · -- created: `_genesis(_genesisMaterial())`
      try unfold t_0b3e_c100
      fpay 26
      fwalk 3
      refine Reaches.callRet (j := 142) (g := t_13e9_c142) rfl
        (materialWide_fwd fork wf al (by omega) (by slen) (by omega)) Scr1.ret fun D q run => ?_
      obtain ⟨_, _, m4, g4, e4, sz4, sc4, hg4⟩ := q
      cases e4
      obtain ⟨a4, m4', g4', _, _, eq4⟩ := genesisMaterialRun fork wf run
      clear run
      have hx4 := (List.cons.inj (St.stack_inj eq4)).1
      subst hx4
      clear eq4
      have fp := (sc4.same 64 (by omega)).trans fp
      have wf := sc4.wf
      have al : m4.size % 32 = 0 := by rw [sz4]; exact al
      have hM : m4.size ≤ L := by rw [sz4]; exact hM
      have hcm := calc_mono hM
      have hcs := congrArg calculateMemoryGasCost sz4
      have fin4 : f + 320 ≤ m4.size := by rw [sz4]; omega
      try unfold t_0b46_c100
      fpay 35
      fwalk 7
      refine Reaches.callRet (j := 143) (g := t_1fe5_c143) rfl
        (genesis_fwd fork (genesisMaterial_lt _ _) gh.fact
          (by rw [genesisMaterial_load, genesisMaterial_state sb2, genesisMaterial_state sb1]; exact gh.stamp) hLb wf fp al hL hM (by omega) (by omega)
          fin4 (by slen) (by omega)) Ret4.ret fun D q _ => ?_
      obtain ⟨_, _, _, _, _, m5, g5, e5, fp, af5, hg5⟩ := q
      cases e5
      have wf := af5.wf
      have al := af5.al
      have hM := af5.cap
      have grow5 := af5.grow
      have hcm := calc_mono hM
      have fin5 : f + 320 + 2144 ≤ m5.size := by
        have := af5.fin
        rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
        exact this
      try unfold t_0b52_c100
      fpay 35
      fwalk 3
      rdfp
      fwalk 5
      wrfp (f + 2720)
      fpay 28
      fwalk 6
      wr (f + 2592)
      fpay 21
      fwalk 4
      wr (f + 2624)
      fpay 54
      fwalk 16
      wr (f + 2656)
      fpay 22
      fwalk 4
      wr (f + 2688)
      fpay 31
      fwalk 2
      rdfp
      fwalk 4
      wrfp (f + 2912)
      fpay 18
      fwalk 3
      wr (f + 2720)
      fpay 25
      fwalk 5
      wr (f + 2752)
      fpay 25
      fwalk 5
      wr (f + 2784)
      fpay 25
      fwalk 5
      wr (f + 2816)
      fpay 25
      fwalk 5
      wr (f + 2848)
      fpay 28
      fwalk 6
      wr (f + 2880)
      fpay 33
      fwalk 3
      rdfp
      fwalk 4
      wrfp (f + 3104)
      fpay 25
      fwalk 3
      rd (f + 2656)
      fwalk 1
      wr (f + 2912)
      fpay 34
      fwalk 4
      rd (f + 2688)
      fwalk 3
      wr (f + 2944)
      fpay 27
      fwalk 6
      wr (f + 2976)
      fpay 25
      fwalk 5
      wr (f + 3008)
      fpay 19
      fwalk 3
      wr (f + 3040)
      fpay 22
      fwalk 4
      wr (f + 3072)
      fpay 25
      fwalk 1
      refine Reaches.jump (g := t_0c10_c178) rfl ?_
      try unfold t_0c10_c178
      fwalk 2
      wr (f + 2464)
      fpay 22
      fwalk 4
      wr (f + 2496)
      fpay 28
      fwalk 6
      wr (f + 2528)
      fpay 27
      fwalk 6
      wr (f + 2560)
      fpay 71
      fwalk 5
      refine Reaches.mono (freshTail_fwd (xn := f + 2464) fork hLb wf fp al hL hM (by omega) (by omega)
        (by omega) (by omega) (by slen) (by omega)) fun o h => Ret1.from h (by omega) ?_ (by decide) (Nat.le_refl _)
      omega
    · -- not created: the blank row
      refine Reaches.mono (freshTail_fwd (xn := f) fork hLb wf fp al hL hM (by omega) (by omega)
        (by omega) (by omega) (by slen) (by omega)) fun o h => Ret1.from h (by omega) ?_ (by decide) (Nat.le_refl _)
      omega

end Blanc.Lift.FlatSafeOwner.Live
