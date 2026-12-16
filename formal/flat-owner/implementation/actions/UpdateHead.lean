import FlatV.LiveHead
import FlatV.LiveRowAt
import FlatV.LiveDigest
import FlatV.EditDigestHead

/-! Forward walks of `_head(e, group)` (entry 172) for every era and group,
including era 1's group 0 while its stored head is untouched (no write, epoch 0)
on a created member: there `_genesisMaterial()` (142) and `_genesis(material)`
(143) compute the genesis head. Also `head(group)` (entry 89). The `*_known`
forms add the returned head's three words from the backward lemmas
(`headRun`, `headPubRun`) applied to the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

set_option hygiene false in
/-- The genesis arm of `_head` (t_228f_c37 on): `_genesisMaterial()`, then
`_genesis(material)`, then return its head. Uses the walk's names `fork`, `gh`,
`hLb`, `hL`, `L`, `f`, `wf`, `fp`, `al`, `hM`. -/
macro "gtail" : tactic => `(tactic| (
  try unfold t_228f_c37
  fpay 27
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
  have hcs := congrArg calculateMemoryGasCost sz4
  have fin4 : f + 192 ≤ m4.size := by rw [sz4]; omega
  try unfold t_0f60_c37
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 143) (g := t_1fe5_c143) rfl
    (genesis_fwd fork (genesisMaterial_lt _ _) gh.fact (by simp only [genesisMaterial_load]; exact gh.stamp)
      hLb wf fp al hL hM (by omega) (by omega) fin4 (by slen) (by omega)) Ret4.ret fun D q _ => ?_
  obtain ⟨_, _, _, _, _, m5, g5, e5, fp5, af5, hg5⟩ := q
  cases e5
  have cm5 := calc_mono af5.cap
  try unfold t_2299_c37
  fpay 40
  fwalk 10
  exact Reaches.ret ⟨_, _, _, _, rfl, af5.trans (by omega) (Nat.le_refl _), by omega⟩))

/-- `_head(e, group)` (entry 172) for every era and group. Era 1's group 0 with an
untouched stored head on a created member computes the genesis head; `gh` (what
creation proves) passes `_genesis`'s two `require(result != 0)` checks. -/
theorem headAll_fwd {eN gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2336 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 20000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: Nat.toB256 eN :: tag :: S) M G) t_21b3_c172
      (Ret1 L 20000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_21b3_c172
  fpay 35
  fwalk 3
  rdfp
  fwalk 5
  wrfp (f + 96)
  fpay 18
  fwalk 3
  wr (f)
  fpay 28
  fwalk 6
  wr (f + 32)
  fpay 25
  fwalk 5
  wr (f + 64)
  fpay 28
  fwalk 6
  wr (0)
  fpay 16
  fwalk 2
  wr (32)
  fpay 70
  fwalk 2
  kc (0) 64 42
  fwalk 4
  wr (0)
  fpay 13
  fwalk 1
  wr (32)
  fpay 79
  fwalk 3
  kc (0) 64 42
  fwalk 1
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 13
  fwalk 1
  sl
  fpay 13
  fwalk 1
  wr (f + 96)
  fpay 22
  fwalk 4
  sl
  fpay 37
  fwalk 9
  wr (f + 128)
  fpay 45
  fwalk 11
  wr (f + 160)
  fpay 35
  fwalk 5
  refine Reaches.branchTo_cases (g := t_2237_c34) rfl (fun h1a => ?_) (fun h1b => ?_)
  · try unfold t_222a_c172
    fpay 44
    fwalk 5
    try unfold t_2237_c34
    fwalk 4
    refine Reaches.branchTo_cases (g := t_224f_c35) rfl (fun h2a => ?_) (fun h2b => ?_)
    · try unfold t_223e_c34
      fpay 53
      fwalk 4
      rd (f + 160)
      fwalk 3
      try unfold t_224f_c35
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h3a => ?_) (fun h3b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h4a => ?_) (fun h4b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h5a => ?_) (fun h5b => ?_)
          · gtail
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h6a => ?_) (fun h6b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h7a => ?_) (fun h7b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h8a => ?_) (fun h8b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h9a => ?_) (fun h9b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
    · try unfold t_224f_c35
      fpay 30
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h10a => ?_) (fun h10b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h11a => ?_) (fun h11b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h12a => ?_) (fun h12b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h13a => ?_) (fun h13b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h14a => ?_) (fun h14b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h15a => ?_) (fun h15b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h16a => ?_) (fun h16b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
  · try unfold t_2237_c34
    fpay 30
    fwalk 4
    refine Reaches.branchTo_cases (g := t_224f_c35) rfl (fun h17a => ?_) (fun h17b => ?_)
    · try unfold t_223e_c34
      fpay 53
      fwalk 4
      rd (f + 160)
      fwalk 3
      try unfold t_224f_c35
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h18a => ?_) (fun h18b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h19a => ?_) (fun h19b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h20a => ?_) (fun h20b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h21a => ?_) (fun h21b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h22a => ?_) (fun h22b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h23a => ?_) (fun h23b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h24a => ?_) (fun h24b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
    · try unfold t_224f_c35
      fpay 30
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h25a => ?_) (fun h25b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h26a => ?_) (fun h26b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h27a => ?_) (fun h27b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h28a => ?_) (fun h28b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h29a => ?_) (fun h29b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h30a => ?_) (fun h30b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h31a => ?_) (fun h31b => ?_)
          · contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1


/-- A return of a head pointer `hp` whose three words are `h`, in the state's
storage `B`: memory grown below `L`, the free pointer `fe` at most `f + K`, the
words from 128 below `f` kept, at most `c` spent out of the potential. -/
abbrev RetHead (L c : Nat) (M : Mem) (S : List B256) (G f K : Nat) (B : Devm) (h : HeadWords) (o : Outcome) :
    Prop :=
  ∃ b' hp m g fe, o = .returned (St b' (Nat.toB256 hp :: S) m g) ∧ b'.state = B.state ∧ After L M m ∧
    HeadIn m f fe hp h ∧ mword m 64 = Nat.toB256 fe ∧ f ≤ fe ∧ fe ≤ f + K ∧ Keeps M m f ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetHead.ret {L c f K : Nat} {M : Mem} {S : List B256} {G : Nat} {B : Devm} {h : HeadWords}
    (o : Outcome) (r : RetHead L c M S G f K B h o) : ∃ D, o = .returned D :=
  let ⟨_, _, _, _, _, e, _⟩ := r; ⟨_, e⟩

/-- `_head(e, group)` with the returned head's words: `headWords` of the state
`b` (the genesis head in era 1's untouched group 0, the stored head otherwise). -/
theorem headAll_known {eN gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (he : eN < 2^64) (hg : gN < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2336 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 20000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: Nat.toB256 eN :: tag :: S) M G) t_21b3_c172
      (RetHead L 20000 M S G f 4288 b (headWords (sto b s.currentTarget) (genesisMaterial s b) eN gN)) := by
  obtain ⟨o, p, run⟩ := headAll_fwd (eN := eN) (gN := gN) (tag := tag) fork gh hLb wf fp al hL hM hf lo fin
    room gas
  obtain ⟨b', x, m, g, rfl, af, hgas⟩ := p
  obtain ⟨a, m', g', hp, fe, sa, eq, hin, rm, l, u, k⟩ :=
    headRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ he hg (SFunc.RunExact.toRun run)
  have hx := (List.cons.inj (St.stack_inj eq)).1
  have hm := St.memory_inj eq
  have hs := St.state_inj eq
  subst hx hm
  exact ⟨_, ⟨b', hp, _, g, fe, rfl, hs.trans sa, af, hin, rm.free, l, u, k, hgas⟩, run⟩

/-- `head(group)` (entry 89) for every group: a zeroed head at `f`, `era()`, then
`_head(era, group)`. -/
theorem headPubAll_fwd {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 880)
    (gas : 23000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: tag :: S) M G) t_0f90_c89 (Ret1 L 23000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_0f90_c89
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 96)
  fpay 18
  fwalk 3
  wr (f)
  fpay 25
  fwalk 5
  wr (f + 32)
  fpay 28
  fwalk 6
  wr (f + 64)
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨_, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, sa1, eq1⟩ := eraRun fork run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 := (St.state_inj eq1).trans sa1
  subst hx
  clear eq1 run
  try unfold t_0fb7_c89
  fpay 25
  fwalk 3
  refine Reaches.callRet (j := 172) (g := t_21b3_c172) rfl
    (headAll_fwd fork (gh.state sb1) hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0a22_c11
  fpay 29
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `head(group)` with the returned head's words. -/
theorem headPubAll_known {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hg : gN < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 880)
    (gas : 23000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: tag :: S) M G) t_0f90_c89
      (RetHead L 23000 M S G f 4384 b
        (headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget)) gN)) := by
  obtain ⟨o, p, run⟩ := headPubAll_fwd (gN := gN) (tag := tag) fork gh hLb wf fp al hL hM hf lo fin room gas
  obtain ⟨b', x, m, g, rfl, af, hgas⟩ := p
  obtain ⟨a, m', g', hp, fe, sa, eq, hin, rm, l, u, k⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg (SFunc.RunExact.toRun run)
  have hx := (List.cons.inj (St.stack_inj eq)).1
  have hm := St.memory_inj eq
  have hs := St.state_inj eq
  subst hx hm
  exact ⟨_, ⟨b', hp, _, g, fe, rfl, hs.trans sa, af, hin, rm.free, l, u, k, hgas⟩, run⟩

/-- `head(uint64(dest >> 64))`, as `editDigest` calls it: the head is edit's `headOf`. -/
theorem headOf_known {dest f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 880)
    (gas : 23000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 (dest / 2^64 % 2^64) :: tag :: S) M G) t_0f90_c89
      (RetHead L 23000 M S G f 4384 b (Edit.headOf s b dest)) :=
  headPubAll_known fork gh (Nat.mod_lt _ (by decide)) hLb wf fp al hL hM hf lo fin room gas

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.headAll_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.headAll_known
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.headPubAll_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.headPubAll_known
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.headOf_known
