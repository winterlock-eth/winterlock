import FlatV.LiveExt
import FlatV.LiveLeaf

/-! Forward walks of `active(id)` (entry 83) and the functions it calls:
`Profiles.builtin` (138), `_admitted` (164), `_plain` (159), `present` (194,
join 73), `_present` (131), `Profiles.builtinProfile` (186) and `_profile`
(130). None of them reverts: every branch is walked, and the values come
from the backward theorems applied to the constructed runs. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Profiles.builtin(id)`: pure. -/
theorem builtin_fwd {id : B256} (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 1000) (gas : 250 ≤ G) :
    Reaches prog s (St b (id :: tag :: S) M G) t_2ee6_c138 (Leaf1 M S G 250) := by
  have push := fork.rules_push0
  unfold t_2ee6_c138
  fpay 35
  fwalk 6
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_2f0f_c138
    fpay 31
    fwalk 5
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
  · try unfold t_2f16_c138
    fpay 33
    fwalk 5
    refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
    · try unfold t_2f3e_c138
      fpay 31
      fwalk 5
      exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
    · try unfold t_2f45_c138
      fpay 33
      fwalk 5
      refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
      · try unfold t_2f6d_c138
        fpay 31
        fwalk 5
        exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
      · try unfold t_2f74_c138
        fpay 31
        fwalk 6
        exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- `_admitted(id)`: era, the status slot; scratch words only. -/
theorem admitted_fwd {id fv : B256} {L : Nat} (fork : CoveredFork s.benvStat.fork) (hML : M.size = L)
    (wf : Mem.Wf M) (fp : mword M 64 = fv) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (room : S.length ≤ 990) (gas : 5000 ≤ G) :
    Reaches prog s (St b (id :: tag :: S) M G) t_1899_c164 (Scr1 M S G 5000) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := hML.le
  have hL : L % 32 = 0 := hML ▸ al
  have hcm := calc_mono hM
  have hcl : calculateMemoryGasCost M.size = calculateMemoryGasCost L := by rw [hML]
  have same : ∀ j, 64 ≤ j → mword M j = mword M j := fun _ _ => rfl
  unfold t_1899_c164
  fpay 29
  fwalk 5
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := q
  cases e1
  try unfold t_18a3_c164
  fpay 19
  fwalk 4
  wrs (0)
  fpay 16
  fwalk 2
  wrs (32)
  fpay 58
  fwalk 2
  kc (0) 64 42
  sl
  fpay 55
  fwalk 12
  refine Reaches.branchTo_cases (g := t_0cee_c14) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_18c9_c164
    fpay 46
    fwalk 9
    refine Reaches.branchTo_cases (g := t_0cee_c14) rfl (fun _ => ?_) (fun _ => ?_)
    · try unfold t_18de_c164
      fpay 33
      fwalk 6
      sret
    · try unfold t_0cee_c14
      fpay 35
      fwalk 3
      try unfold t_0cf1_c15
      fwalk 5
      sret
  · try unfold t_0cee_c14
    fpay 35
    fwalk 3
    try unfold t_0cf1_c15
    fwalk 5
    sret

/-- `_plain(account)`: size probe and a one-byte copy to word 0. -/
theorem plain_fwd {a fv : B256} {L : Nat} (fork : CoveredFork s.benvStat.fork) (hML : M.size = L)
    (wf : Mem.Wf M) (fp : mword M 64 = fv) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (room : S.length ≤ 1000) (gas : 5500 ≤ G) :
    Reaches prog s (St b (a :: tag :: S) M G) t_3c51_c159 (Scr1 M S G 5500) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := hML.le
  have hL : L % 32 = 0 := hML ▸ al
  have hcm := calc_mono hM
  have hcl : calculateMemoryGasCost M.size = calculateMemoryGasCost L := by rw [hML]
  have same : ∀ j, 64 ≤ j → mword M j = mword M j := fun _ _ => rfl
  unfold t_3c51_c159
  fpay 16
  fwalk 3
  xsize
  fpay 26
  fwalk 2
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_3c5a_c159
    fpay 20
    fwalk 4
    refine Reaches.extcopy1 fork (by rfl) (by rfl) al
      (by omega) (by omega) fun Mc gc szc wfc kc gc1 gc2 => ?_
    have same := fun j (hj : 64 ≤ j) => (kc wf j (by omega)).trans (same j hj)
    have fp := (kc wf 64 (by omega)).trans fp
    have wf := wfc wf
    have al : Mc.size % 32 = 0 := by rw [szc]; exact al
    fpay 51
    fwalk 2
    rd (0)
    gwalk 6
    try unfold t_3c6a_c76
    fwalk 4
    sret
  · try unfold t_3c6a_c76
    fpay 27
    fwalk 4
    sret

/-- `present(p)` from the adapter hash check on (entry 73). -/
theorem present73_fwd {w z fv : B256} {p L : Nat} (fork : CoveredFork s.benvStat.fork) (hML : M.size = L)
    (hLb : M.size ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = fv) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (hp : p + 128 ≤ M.size) (room : S.length ≤ 990) (gas : 8600 ≤ G) :
    Reaches prog s (St b (w :: z :: Nat.toB256 p :: tag :: S) M G) t_3498_c73 (Scr1 M S G 8600) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := hML.le
  have hL : L % 32 = 0 := hML ▸ al
  have hcm := calc_mono hM
  have hcl : calculateMemoryGasCost M.size = calculateMemoryGasCost L := by rw [hML]
  have same : ∀ j, 64 ≤ j → mword M j = mword M j := fun _ _ => rfl
  unfold t_3498_c73
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_349f_c73
    fpay 46
    fwalk 4
    rd (p + 64)
    fwalk 4
    refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
    · try unfold t_34c0_c73
      fpay 36
      fwalk 4
      rd (p + 64)
      fwalk 1
      refine Reaches.callRet (j := 159) (g := t_3c51_c159) rfl
        (plain_fwd fork rfl wf fp al big (by slen) (by omega)) Scr1.ret fun D q _ => ?_
      scrs q
      try unfold t_34cc_c73
      fpay 30
      fwalk 4
      refine Reaches.branchTo_cases (g := t_34f6_c74) rfl (fun _ => ?_) (fun _ => ?_)
      · try unfold t_34d3_c73
        fpay 42
        fwalk 4
        rd (p + 96)
        fwalk 3
        rd (p + 64)
        fwalk 2
        xhash
        fpay 44
        fwalk 1
        try unfold t_34f6_c74
        fwalk 2
        refine Reaches.jump (g := t_0a22_c11) rfl ?_
        try unfold t_0a22_c11
        fwalk 5
        sret
      · try unfold t_34f6_c74
        fpay 41
        fwalk 2
        refine Reaches.jump (g := t_0a22_c11) rfl ?_
        try unfold t_0a22_c11
        fwalk 5
        sret
    · try unfold t_34fb_c73
      fpay 36
      fwalk 4
      rd (p + 96)
      fwalk 2
      sret
  · try unfold t_0a22_c11
    fpay 29
    fwalk 5
    sret

/-- `present(p)` (entry 194) for a profile laid out at `p`. -/
theorem present194_fwd {fv : B256} {p L : Nat} (fork : CoveredFork s.benvStat.fork) (hML : M.size = L)
    (hLb : M.size ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = fv) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (hp : p + 128 ≤ M.size) (room : S.length ≤ 990) (gas : 17500 ≤ G) :
    Reaches prog s (St b (Nat.toB256 p :: tag :: S) M G) t_3464_c194 (Scr1 M S G 17500) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := hML.le
  have hL : L % 32 = 0 := hML ▸ al
  have hcm := calc_mono hM
  have hcl : calculateMemoryGasCost M.size = calculateMemoryGasCost L := by rw [hML]
  have same : ∀ j, 64 ≤ j → mword M j = mword M j := fun _ _ => rfl
  unfold t_3464_c194
  fpay 38
  fwalk 6
  rd (p)
  fwalk 1
  refine Reaches.callRet (j := 159) (g := t_3c51_c159) rfl
    (plain_fwd fork rfl wf fp al big (by slen) (by omega)) Scr1.ret fun D q _ => ?_
  scrs q
  try unfold t_3471_c194
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_3498_c73) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_3478_c194
    fpay 36
    fwalk 4
    rd (p + 32)
    fwalk 1
    rd (p)
    fwalk 2
    xhash
    fpay 3
    fwalk 1
    exact Reaches.mono (present73_fwd fork rfl (by omega) wf fp al (by omega) (by omega) (by slen) (by omega))
      fun o h => Scr1.from h (by omega) ⟨wf, same⟩ (by omega) (by decide)
  · exact Reaches.mono (present73_fwd fork rfl (by omega) wf fp al (by omega) (by omega) (by slen) (by omega))
      fun o h => Scr1.from h (by omega) ⟨wf, same⟩ (by omega) (by decide)

/-- `_present(id, p)` (entry 131). -/
theorem present131_fwd {id fv : B256} {p L : Nat} (fork : CoveredFork s.benvStat.fork) (hML : M.size = L)
    (hLb : M.size ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = fv) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (hp : p + 128 ≤ M.size) (room : S.length ≤ 980) (gas : 18500 ≤ G) :
    Reaches prog s (St b (Nat.toB256 p :: id :: tag :: S) M G) t_1905_c131 (Scr1 M S G 18500) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := hML.le
  have hL : L % 32 = 0 := hML ▸ al
  have hcm := calc_mono hM
  have hcl : calculateMemoryGasCost M.size = calculateMemoryGasCost L := by rw [hML]
  have same : ∀ j, 64 ≤ j → mword M j = mword M j := fun _ _ => rfl
  unfold t_1905_c131
  fpay 30
  fwalk 5
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := q
  cases e1
  try unfold t_190f_c131
  fpay 35
  fwalk 6
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1919_c131
    fpay 27
    fwalk 3
    refine Reaches.callRet (j := 194) (g := t_3464_c194) rfl
      (present194_fwd fork rfl hLb wf fp al big hp (by slen) (by omega)) Scr1.ret fun D q _ => ?_
    scrs q
    try unfold t_1921_c131
    fpay 43
    fwalk 2
    refine Reaches.jump (g := t_0460_c3) rfl ?_
    try unfold t_0460_c3
    fwalk 6
    sret
  · try unfold t_1926_c131
    fpay 41
    fwalk 4
    rd (p + 96)
    fwalk 3
    rd (p + 64)
    fwalk 2
    xhash
    fpay 33
    fwalk 6
    sret

/-- `Profiles.builtinProfile(code)` (entry 186): two allocations. -/
theorem builtinProfileAny_fwd {c : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 576 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 1000)
    (gas : 1600 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (c :: tag :: S) M G) t_3504_c186 (Ret1 L 1600 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_3504_c186
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 18
  fwalk 3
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
  fpay 25
  fwalk 5
  wr (f + 128)
  fpay 28
  fwalk 6
  wr (f + 160)
  fpay 38
  fwalk 6
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_3541_c186
    fpay 38
    fwalk 6
    refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
    · try unfold t_354c_c186
      fpay 34
      fwalk 3
      rdfp
      fwalk 4
      wrfp (f + 384)
      fpay 18
      fwalk 3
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
      fpay 25
      fwalk 5
      wr (f + 320)
      fpay 28
      fwalk 6
      wr (f + 352)
      fpay 33
      fwalk 3
      rdfp
      fwalk 4
      wrfp (f + 576)
      fpay 16
      fwalk 2
      wr (f + 384)
      fpay 22
      fwalk 4
      wr (f + 416)
      fpay 31
      fwalk 7
      wr (f + 448)
      fpay 22
      fwalk 4
      wr (f + 480)
      fpay 21
      fwalk 4
      wr (f + 512)
      fpay 22
      fwalk 4
      wr (f + 544)
      fpay 52
      fwalk 1
      refine Reaches.jump (g := t_34f6_c74) rfl ?_
      try unfold t_34f6_c74
      fwalk 2
      refine Reaches.jump (g := t_0a22_c11) rfl ?_
      try unfold t_0a22_c11
      fwalk 5
      ret1
    · try unfold t_3619_c186
      fpay 35
      fwalk 4
      rdfp
      fwalk 4
      wrfp (f + 384)
      fpay 18
      fwalk 3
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
      fpay 25
      fwalk 5
      wr (f + 320)
      fpay 28
      fwalk 6
      wr (f + 352)
      fpay 33
      fwalk 3
      rdfp
      fwalk 4
      wrfp (f + 576)
      fpay 16
      fwalk 2
      wr (f + 384)
      fpay 22
      fwalk 4
      wr (f + 416)
      fpay 31
      fwalk 7
      wr (f + 448)
      fpay 22
      fwalk 4
      wr (f + 480)
      fpay 27
      fwalk 6
      wr (f + 512)
      fpay 19
      fwalk 3
      wr (f + 544)
      fpay 52
      fwalk 1
      refine Reaches.jump (g := t_34f6_c74) rfl ?_
      try unfold t_34f6_c74
      fwalk 2
      refine Reaches.jump (g := t_0a22_c11) rfl ?_
      try unfold t_0a22_c11
      fwalk 5
      ret1
  · try unfold t_36e7_c186
    fpay 35
    fwalk 4
    rdfp
    fwalk 4
    wrfp (f + 384)
    fpay 18
    fwalk 3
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
    fpay 25
    fwalk 5
    wr (f + 320)
    fpay 28
    fwalk 6
    wr (f + 352)
    fpay 33
    fwalk 3
    rdfp
    fwalk 4
    wrfp (f + 576)
    fpay 16
    fwalk 2
    wr (f + 384)
    fpay 22
    fwalk 4
    wr (f + 416)
    fpay 31
    fwalk 7
    wr (f + 448)
    fpay 22
    fwalk 4
    wr (f + 480)
    fpay 27
    fwalk 6
    wr (f + 512)
    fpay 19
    fwalk 3
    wr (f + 544)
    fpay 40
    fwalk 1
    refine Reaches.jump (g := t_0a22_c11) rfl ?_
    try unfold t_0a22_c11
    fwalk 5
    ret1

/-- `builtinProfileAny_fwd` for memory already holding the free pointer's word. -/
theorem builtinProfile_fwd {c : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 576 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 1000)
    (gas : 1600 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (c :: tag :: S) M G) t_3504_c186 (Ret1 L 1600 M S G) :=
  builtinProfileAny_fwd (big := by omega) fork hLb wf fp al hL hM hf lo room gas

/-- `_profile(id)` (entry 130): a blank descriptor, then the built-in one or
the six stored words. -/
theorem profileAny_fwd {id : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 768 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 990)
    (gas : 15000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (id :: tag :: S) M G) t_1d1e_c130 (Ret1 L 15000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1d1e_c130
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 18
  fwalk 3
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
  fpay 25
  fwalk 5
  wr (f + 128)
  fpay 25
  fwalk 5
  wr (f + 160)
  fpay 30
  fwalk 4
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := q
  cases e1
  try unfold t_1d58_c130
  fpay 43
  fwalk 9
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1d65_c130
    fpay 18
    fwalk 3
    wr (0)
    fpay 22
    fwalk 4
    wr (32)
    fpay 82
    fwalk 4
    kc (0) 64 42
    fwalk 1
    rdfp
    fwalk 4
    wrfp (f + 384)
    fpay 13
    fwalk 1
    sl
    fpay 25
    fwalk 5
    wr (f + 192)
    fpay 19
    fwalk 3
    sl
    fpay 28
    fwalk 6
    wr (f + 224)
    fpay 19
    fwalk 3
    sl
    fpay 37
    fwalk 9
    wr (f + 256)
    fpay 19
    fwalk 3
    sl
    fpay 19
    fwalk 3
    wr (f + 288)
    fpay 19
    fwalk 3
    sl
    fpay 19
    fwalk 3
    wr (f + 320)
    fpay 22
    fwalk 4
    sl
    fpay 31
    fwalk 7
    wr (f + 352)
    fpay 46
    fwalk 1
    refine Reaches.jump (g := t_0cee_c14) rfl ?_
    try unfold t_0cee_c14
    fwalk 3
    try unfold t_0cf1_c15
    fwalk 5
    ret1
  · try unfold t_1ddc_c130
    fpay 28
    fwalk 4
    refine Reaches.callRet (j := 186) (g := t_3504_c186) rfl
      (builtinProfileAny_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega))
      Ret1.ret fun D q _ => ?_
    obtain ⟨_, _, m1, g1, e1, af1, hg1⟩ := q
    cases e1
    have cm1 := calc_mono af1.cap
    try unfold t_0cee_c14
    fpay 35
    fwalk 3
    try unfold t_0cf1_c15
    fwalk 5
    exact Reaches.ret ⟨_, _, _, _, rfl, af1.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `profileAny_fwd` for memory already holding the free pointer's word. -/
theorem profile_fwd {id : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 768 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 15000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (id :: tag :: S) M G) t_1d1e_c130 (Ret1 L 15000 M S G) :=
  profileAny_fwd (big := by omega) fork hLb wf fp al hL hM hf lo room gas

/-- `active(id)` from the status test on (entry 18). -/
theorem active18_fwd {w z : B256} {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 768 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 970) (gas : 35000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (w :: z :: Nat.toB256 id :: tag :: S) M G) t_1040_c18 (Ret1 L 35000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1040_c18
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1047_c18
    fpay 35
    fwalk 6
    refine Reaches.callRet (j := 130) (g := t_1d1e_c130) rfl
      (profile_fwd fork hLb wf fp al hL hM hf lo fin (by slen) (by omega)) Ret1.ret fun D q run => ?_
    obtain ⟨_, x1, m1, g1, e1, af1, hg1⟩ := q
    cases e1
    obtain ⟨_, _, _, _, room1, _, _, eq1⟩ := profileRun (n := 0) fork hid ⟨wf, fp, lo, by omega⟩ run
    have hx := (List.cons.inj (St.stack_inj eq1)).1
    subst hx
    have hm := St.memory_inj eq1
    have fp1 : mword m1 64 = Nat.toB256 (f + profileSpace id) := by rw [hm]; exact room1.free
    have sp := profileSpace_le id
    have fin1 : f + profileSpace id ≤ m1.size := by
      have := af1.fin
      rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have cm1 := calc_mono af1.cap
    try unfold t_054f_c18
    fpay 22
    fwalk 2
    refine Reaches.callRet (j := 131) (g := t_1905_c131) rfl
      (present131_fwd fork rfl (by have := af1.cap; omega) af1.wf fp1 af1.al (by omega) (by omega) (by slen)
        (by omega)) Scr1.ret fun D q _ => ?_
    obtain ⟨_, _, m2, g2, e2, sz2, sc2, hg2⟩ := q
    cases e2
    have cs2 := congrArg calculateMemoryGasCost sz2
    try unfold t_0a22_c11
    fpay 29
    fwalk 5
    exact Reaches.ret ⟨_, _, _, _, rfl, (af1.scratch sz2 sc2).trans (by omega) (Nat.le_refl _), by omega⟩
  · try unfold t_0a22_c11
    fpay 29
    fwalk 5
    ret1

/-- `active(id)` (entry 83). -/
theorem active_fwd {id f L : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 768 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 960)
    (gas : 43000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1010_c83 (Ret1 L 43000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1010_c83
  fpay 30
  fwalk 5
  refine Reaches.callRet (j := 164) (g := t_1899_c164) rfl
    (admitted_fwd fork rfl wf fp al (by omega) (by slen) (by omega)) Scr1.ret fun D q _ => ?_
  scr q
  try unfold t_101a_c83
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_1040_c18) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1021_c83
    fpay 20
    fwalk 4
    wr (0)
    fpay 16
    fwalk 2
    wr (32)
    fpay 58
    fwalk 2
    kc (0) 64 42
    sl
    fpay 50
    fwalk 6
    exact Reaches.mono (active18_fwd fork hid hLb wf fp al hL hM hf lo (by omega) (by slen) (by omega))
      fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
  · exact Reaches.mono (active18_fwd fork hid hLb wf fp al hL hM hf lo (by omega) (by slen) (by omega))
      fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)

end Blanc.Lift.FlatSafeOwner.Live
