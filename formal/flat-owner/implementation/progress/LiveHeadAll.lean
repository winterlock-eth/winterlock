import FlatV.LiveRowAt
import FlatV.LiveLeaf
import FlatV.DigestMemory
import FlatV.LiveDigest

/-! Forward walks of `_head(e, group)` (entry 172), `head(group)` (entry 89)
and `retireDigest`'s body (entry 105) for every era and group, including era
1's group 0 while its stored head is untouched on a created member: there
`_genesisMaterial()` (142) and `_genesis(material)` (143) compute the genesis
head, and `GenesisHashes` passes `_genesis`'s two `require(result != 0)`
checks. They start from any memory of at least 96 bytes (`big`), so a getter
call (free pointer 128 above the memory size 96) can use them too. They are
the only head walks: actions/UpdateHead's `headPubAll_fwd` and `*_known` forms use them. -/
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

set_option hygiene false in
/-- The genesis arm of `_head` (t_228f_c37 on): `_genesisMaterial()`, then
`_genesis(material)`, then return its head. Uses the walk's names `fork`, `gh`,
`hLb`, `hL`, `L`, `f`, `wf`, `fp`, `al`, `hM`. -/
macro "vgtail" : tactic => `(tactic| (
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

/-- `_head(e, group)` (entry 172) for every era and group, from any memory of at least 96 bytes. Era 1's group 0 with an
untouched stored head on a created member computes the genesis head; `gh` (what
creation proves) passes `_genesis`'s two `require(result != 0)` checks. -/
theorem headEvery_fwd {eN gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2336 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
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
          · vgtail
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h6a => ?_) (fun h6b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h9a => ?_) (fun h9b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h13a => ?_) (fun h13b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h16a => ?_) (fun h16b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h21a => ?_) (fun h21b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h24a => ?_) (fun h24b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h28a => ?_) (fun h28b => ?_)
          · exfalso; contradiction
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
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h31a => ?_) (fun h31b => ?_)
          · exfalso; contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1

/-- `head(group)` (entry 89) for every group: a zeroed head at `f`, `era()`, then
`_head(era, group)`. -/
theorem headPubEvery_fwd {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2432 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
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
    (headEvery_fwd fork (gh.state sb1) hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0a22_c11
  fpay 29
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `retireDigest(signer, group, deadline)` (entry 105): `head(group)` for every
group, the body `abi.encode(group, head.epoch, deadline)`, its hash and
`_statement(RetireGroup, signer, body)`. -/
theorem retireDigestEvery_fwd {dl gN zN f L : Nat} (fork : CoveredFork s.benvStat.fork) (hg : gN < 2^64)
    (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 4576 ≤ L) (hf : f + 7008 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 12)
    (gas : 64000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 gN :: Nat.toB256 zN :: tag :: S) M G) t_0a28_c105
      (Ret1 L 64000 M S G) := by
  have push := fork.rules_push0
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  obtain ⟨K, hK⟩ : ∃ K, L = K + 4576 := ⟨L - 4576, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  unfold t_0a28_c105
  fpay 42
  fwalk 9
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (headPubEvery_fwd (L := K) fork gh (by omega) wf fp al (by omega) (by omega) (by omega) lo big (by slen)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, hp, fe, sa1, eq1, hin, room1, flo, fhi, keep1⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1 run
  have fp : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have wf := room1.wf
  have al := af1.al
  have grow1 := af1.grow
  have cap1 := af1.cap
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  have hl := hin.lo
  have hh := hin.hi
  have gh := gh.state sb1
  try unfold t_0a39_c105
  fpay 65
  fwalk 3
  refine Reaches.mread (i' := hp + 32) (n := _) (by onorm; omega) rfl al (by omega) (by wroom) ?_
  fwalk 2
  rdfp
  fwalk 12
  wrt (fe + 32)
  have s1 : Mw.size ≤ K + 128 := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (fe + 64)
  have s2 : Mw.size ≤ K + 160 := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (fe + 96)
  have s3 : Mw.size ≤ K + 192 := by omega
  clear top
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 165) (g := t_0a07_c165) rfl
    (body_fwd fork (by wv) (by decide) hz gh
      hLb wf fp al hL (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0979_c10
  fpay 33
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
