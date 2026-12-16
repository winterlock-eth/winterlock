import FlatV.ViewFlags
import FlatV.ViewRead
import FlatV.LiveRowAt
import FlatV.EditHistoryRoot

/-! `historyRoot(row)`: the stored dated root of a row, or for era 1's
genesis row 0 the computed `Registration.date(0, stamp, _created)`. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def historySelector : Nat := 0x6976cb67

/-- The three `require(result != 0)` checks of era 1's computed genesis row 0:
the bootstrap fact and the row's stamp (`GenesisHashes`), and its dated root. -/
structure HistoryHashes (s : Sevm) (b : Devm) : Prop where
  genesis : GenesisHashes s b
  date : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0

/-- Three stack words below the top replaced by equal ones. -/
theorem words3_eq {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {d x y z x' y' z' : B256}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (k : Reaches fs s (St b (d :: x' :: y' :: z' :: S) M G) f P) :
    Reaches fs s (St b (d :: x :: y :: z :: S) M G) f P := by
  subst hx hy hz
  exact k

/-- `Registration.date(prior, stamp, at)` (entry 175): the four words at
`f + 32`, the length at `f`, the free pointer moved to `f + 160`, and the
nonzero check of the hash. -/
theorem date_fwd {at_ stamp prior f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (nz : Edit.dateHash prior stamp at_ ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 160 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 at_ :: Nat.toB256 stamp :: Nat.toB256 prior :: tag :: S) M G)
      t_22a4_c175 (Ret1 L 400 M S G) := by
  have shifts := fork.rules_shifts
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_22a4_c175
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wr (f + 32)
  have W : WordsAt Mw (f + 32) [0xec60bb6eccff9fe0720613e7b20a3c2f689f70b14f4dc69075e26e230ce1a2bd] :=
    ⟨vk.trans (by wv), trivial⟩
  fpay 25
  fwalk 5
  wr (f + 64)
  wsnoc W prior
  fpay 25
  fwalk 5
  wr (f + 96)
  wsnoc W stamp
  fpay 25
  fwalk 5
  wr (f + 128)
  wsnoc W at_
  fpay 45
  fwalk 5
  rdfp
  fwalk 6
  wr (f)
  have v0 : FlatSafeOwner.mword Mw f = Nat.toB256 128 := vk.trans (by wv)
  wkeep W
  fpay 16
  fwalk 2
  wrfp (f + 160)
  carry v0 f
  wkeep W
  fpay 110
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 128 54
  have hk := kec_wordsAt _ W
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceMul] at hk
  have e : Hk ([0xec60bb6eccff9fe0720613e7b20a3c2f689f70b14f4dc69075e26e230ce1a2bd, prior, stamp,
      at_].flatMap (be 32)) = Edit.dateHash prior stamp at_ := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Edit.dateHash, List.append_assoc]
  rw [hk, e]
  fwalk 8
  refine Reaches.branchTo_cases (g := t_0460_c3) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    have hlt : Edit.dateHash prior stamp at_ < 2^256 := by
      unfold Edit.dateHash; rw [← Hk_mod]; exact Nat.mod_lt _ (by decide)
    onorm at h
    omega
  · try unfold t_0460_c3
    fpay 31
    fwalk 6
    ret1

/-- The walk of entry 95 for any row: `era()`, `_genesisRow`, then the
stored root, or era 1's genesis row 0 (0 while `_created` is unset). -/
theorem history_fwd {row f L : Nat} (fork : CoveredFork s.benvStat.fork) (hh : HistoryHashes s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 2304 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
    (room : S.length ≤ 890)
    (gas : 25000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 row :: tag :: S) M G) t_0ef4_c95 (RetW L 25000 M S G) := by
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
    retw
  · -- era 1's genesis row 0
    try unfold t_0f2e_c95
    fpay 16
    fwalk 3
    sl
    fpay 46
    fwalk 8
    refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
    · -- `_created` unset: 0
      try unfold t_0f4e_c95
      fpay 30
      fwalk 5
      retw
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
      try unfold t_0f60_c95
      fpay 22
      fwalk 2
      refine Reaches.callRet (j := 143) (g := t_1fe5_c143) rfl
        (genesisAny_fwd fork (genesisMaterial_lt _ _) hh.genesis.fact hh.genesis.stamp hLb wf fp al hL hM
          (by omega) lo (by omega) (by slen) (by omega)) Ret4.ret fun D q run => ?_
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
      refine words3_eq (x' := Nat.toB256 (createdWord (sto b s.currentTarget)))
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
        (date_fwd fork hh.date hLb wf fp5 al hL hM (by omega) (by omega) fin5 (by slen) (by omega))
        Ret1.ret fun D q _ => ?_
      obtain ⟨_, _, m6, g6, e6, af6, hg6⟩ := q
      cases e6
      have af : After L M m6 := (af6.trans af5.grow (Nat.le_refl _)).trans (by omega) (Nat.le_refl _)
      have cm6 := calc_mono af6.cap
      try unfold t_0cee_c14
      fpay 35
      fwalk 3
      try unfold t_0cf1_c15
      fwalk 5
      exact Reaches.ret ⟨_, _, _, _, rfl, Grown.of_after af, by omega⟩

/-- `historyRoot(row)` returns `historyOf`: the stored dated root `dated[row]`,
or era 1's computed genesis root (0 before `_created` is set). -/
theorem historyRoot_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = historySelector) (width : cdw s 4 < 2^128) (hh : HistoryHashes s b)
    (gas : 28000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (Edit.historyOf s b (cdw s 4))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 222) (cost := 133) (f := t_031f_c222) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_031f_c222
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 94) (g := t_409e_c94) rfl (decodeExact fork lo hi width (by simp) (by omega))
    Arg.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL8192⟩ : ∃ L, L = 8192 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have hM : startMem.size ≤ L := by rw [startSize]; omega
  have k1 : calculateMemoryGasCost L = 896 := by subst hL8192; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  have hh1 : HistoryHashes s b1 :=
    ⟨hh.genesis.state sb1, by rw [genesisMaterial_state sb1, sto_state sb1]; exact hh.date⟩
  try unfold t_032d_c222
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 95) (g := t_0ef4_c95) rfl
    (history_fwd (L := L) fork hh1 hLb wf fp al hL hM (by omega) (by decide) (by rw [startSize])
      (by simp) (by omega)) RetW.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, fe, sa2, _, eq2, room2, flo, fhi, _⟩ :=
    Edit.historyRun (n := 0) fork (by omega) ⟨wf, fp, by decide, by norm_num⟩ run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hx hm
  have cm2 := calc_mono af2.cap
  have fr : mword m2 64 = Nat.toB256 fe := room2.free
  have big : 96 ≤ m2.size := by have := af2.grow; rw [startSize] at this; omega
  rw [Edit.historyOf_state sb1, ← toBytes_toB256]
  exact returnWord rfl fork hLb room2.wf fr af2.al hL af2.cap (by omega) room2.low big (by simp)
    (by omega)

end Blanc.Lift.FlatSafeOwner.Views
