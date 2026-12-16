import FlatV.UpdateEncoding
import FlatV.EditDeleteGuard
import FlatV.EditPack

/-! The deleting branch of `edit` (`next.profile == 0`, entry 87 from block
10fa, joins 19 to 21) up to the join 23 before `_manager(survivor)`: the
blank key, the two encodings and their hashes (170, 134), the copy of
`next` (132), `_advance` (133), the five row words and the dated word set
to zero, `_rootWritten` for row 0 and the `Written` event. The storage
effect is edit's description (`Advanced`, `RowWords`, `DateClear`,
`RootMark`). -/

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm

/-- `LOG3` of a window inside memory. -/
theorem Reaches.log3D {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256} {f : SFunc} {G : Nat}
    {P : Outcome → Prop} {i sz t1 t2 t3 : B256} {i' sz' : Nat} (hstatic : s.isStatic = false)
    (hi : i.toNat = i') (hsz : sz.toNat = sz') (al : M.size % 32 = 0) (hin : i' + sz' ≤ M.size)
    (gas : gLog + gLogdata * sz' + gLogtopic * 3 ≤ G)
    (k : ∀ g, g + (gLog + gLogdata * sz' + gLogtopic * 3) = G →
      Reaches fs s (St (b.addLog ⟨s.currentTarget, [t1, t2, t3], (M.read i' sz').1⟩) S M g) f P) :
    Reaches fs s (St b (i :: sz :: t1 :: t2 :: t3 :: S) M G) (.next (.reg (.log 3)) f) P :=
  Reaches.pay _ gas fun g eq => Reaches.back (fun _ r => rx_log3In hstatic hi hsz rfl al hin rfl r) (k g eq.symm)

end Blanc.Lift.Forward

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A window of whole words whose words are kept reads the same bytes. -/
theorem read_keep {m m' : Mem} : ∀ (k i : Nat),
    (∀ j, i ≤ j → j + 32 ≤ i + 32 * k → mword m' j = mword m j) → (m'.read i (32 * k)).1 = (m.read i (32 * k)).1
  | 0, i, _ => by
    rw [List.eq_nil_of_length_eq_zero (by rw [read_fst, sliceD_length] : (m'.read i (32 * 0)).1.length = 0),
      List.eq_nil_of_length_eq_zero (by rw [read_fst, sliceD_length] : (m.read i (32 * 0)).1.length = 0)]
  | k + 1, i, h => by
    rw [show 32 * (k + 1) = 32 + 32 * k by omega, read_succ, read_succ, h i (Nat.le_refl _) (by omega),
      read_keep k (i + 32) fun j h1 h2 => h j (by omega) (by omega)]

theorem Reaches.third_eq {fs : List SFunc} {f : SFunc} {P : Outcome → Prop} {d e x y : B256}
    (h : x = y) (k : Reaches fs s (St b (d :: e :: y :: S) M G) f P) :
    Reaches fs s (St b (d :: e :: x :: S) M G) f P := h ▸ k

/-- The memory key encoder (entry 170): the six words at `k` to `p`; returns
`p + 192`. The free pointer is not moved. -/
theorem encodeMem_fwd {p k f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hk : k + 192 ≤ M.size) (hp : p + 192 ≤ L) (hpf : f ≤ p)
    (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 1000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 p :: Nat.toB256 k :: tag :: S) M G) t_46f4_c170
      (RetQ L 1000 M S G (p + 192) p (fun _ => True)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_46f4_c170
  fpay 38
  fwalk 8
  rd (k)
  fwalk 1
  wr (p)
  pkeep kp p
  fpay 31
  fwalk 3
  rd (k + 32)
  fwalk 3
  wr (p + 32)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (k + 64)
  fwalk 4
  wr (p + 64)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (k + 96)
  fwalk 4
  wr (p + 96)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (k + 128)
  fwalk 4
  wr (p + 128)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (k + 160)
  fwalk 4
  wr (p + 160)
  pkeep kp p
  fpay 41
  fwalk 2
  refine Reaches.jump (g := t_0a22_c11) rfl ?_
  try unfold t_0a22_c11
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, kp, trivial, by omega⟩

/-- The calldata key encoder (entry 134, through 197): `next` at `p`; returns
`p + 192`. The free pointer is not moved. -/
theorem encodeCd_fwd {p f L : Nat} (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hp : p + 192 ≤ L) (hpf : f ≤ p)
    (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 980)
    (gas : 2000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 p :: Nat.toB256 68 :: tag :: S) M G) t_475d_c134
      (RetQ L 2000 M S G (p + 192) p (fun _ => True)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_475d_c134
  fpay 40
  fwalk 8
  try onorm
  refine Reaches.callRet (j := 197) (g := t_45ff_c197) rfl
    (encodeKey_fwd (pos := p) fork fits hLb wf fp al hL hM hp hpf lo fin (by slen) (by omega)) Ret0K.ret
    fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, af1, hin, kp1, hg1⟩ := r
  cases e1
  have hM1 := af1.cap
  have gr1 := af1.grow
  have cm1 := calc_mono hM1
  try unfold t_0a22_c11
  fpay 29
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, hin, af1, kp1, trivial, by omega⟩

/-- The allocator's return (entry 180): the pointer `f` pushed, the free
pointer moved to `f + 192`, the rest of memory and its size bounds kept. -/
abbrev RetAlloc (L c : Nat) (M : Mem) (S : List B256) (G f : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (Nat.toB256 f :: S) m g) ∧ Mem.Wf m ∧ m.size % 32 = 0 ∧
    M.size ≤ m.size ∧ m.size ≤ L ∧ mword m 64 = Nat.toB256 (f + 192) ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetAlloc.ret {L c : Nat} {M : Mem} {S : List B256} {G f : Nat} (o : Outcome)
    (h : RetAlloc L c M S G f o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The allocator of a six-word memory struct (entry 180): returns the free
pointer `f` and moves it to `f + 192`. -/
theorem alloc_fwd {f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 990)
    (gas : 300 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (tag :: S) M G) t_3ecb_c180 (RetAlloc L 300 M S G f) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_3ecb_c180
  fpay 63
  fwalk 2
  rdfp
  fwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    (try onorm at h)
    all_goals (try simp only [show ¬ (18446744073709551615 < f + 192) by omega, show ¬ (f + 192 < f) by omega,
      ↓reduceIte] at h)
    all_goals (
      have h2 := congrArg B256.toNat h
      rw [Edit.toB256_or (by decide) (by decide), eqCheck_eq, toNat_toB256', toNat_toB256'] at h2
      simp at h2)
  try unfold t_3f13_c180
  fpay 14
  fwalk 2
  wrfp (f + 192)
  fpay 21
  fwalk 1
  exact Reaches.ret ⟨_, _, _, rfl, wf, al, by omega, hM, fp, by omega⟩

/-- The copy of the calldata `Key` at `68` into a new memory struct (entry 132,
`next` as `Key memory`); the field checks pass by `fits`. -/
theorem copy {n f L : Nat} (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (hn : 260 ≤ n) (hn' : n < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 3000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 68 :: Nat.toB256 n :: tag :: S) M G) t_476b_c132
      (RetP L 3000 M S G f (f + 192)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have f1 := fits.account
  have f2 := fits.first
  have f3 := fits.depth
  have f4 := fits.mask
  simp only [keyWord, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at f1 f2 f3 f4
  unfold t_476b_c132
  fpay 47
  cwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_477c_c132
  fpay 27
  cwalk 4
  refine Reaches.callRet (j := 180) (g := t_3ecb_c180) rfl
    (alloc_fwd fork hLb wf fp al hL hM hf lo fin (by slen) (by omega)) RetAlloc.ret fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, wf1, al1, gr1, cap1, fp1, hg1⟩ := r
  cases e1
  have fp := fp1
  have wf := wf1
  have al := al1
  have hM := cap1
  have hcm := calc_mono hM
  try unfold t_4785_c132
  fpay 20
  fwalk 4
  wr (f)
  fpay 34
  fwalk 8
  wr (f + 32)
  fpay 33
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (arg160_fwd (a := 132) (by decide) f1 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_479f_c132
  fpay 20
  fwalk 4
  wr (f + 64)
  fpay 33
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 164) (by decide) f2 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_47b0_c132
  fpay 20
  fwalk 4
  wr (f + 96)
  fpay 33
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 196) (by decide) f3 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_47c1_c132
  fpay 20
  fwalk 4
  wr (f + 128)
  fpay 33
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 228) (by decide) f4 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e5, _⟩ := r
  cases e5
  try unfold t_3fb3_c132
  fpay 20
  fwalk 4
  wr (f + 160)
  fpay 30
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, rfl, by omega, fp, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    by omega⟩

/-- `fieldBytes` of the all-zero key. -/
theorem blankBytes : Edit.fieldBytes (fun _ => 0) = List.replicate 192 0 := by decide

/-- The deleting branch's guard: the blank key, the hashes of `abi.encode(next)`
and `abi.encode(blank)` agree, the target is occupied and no possession proof
is given. Ends at the copy of `next` (block 11c3) with the blank key's pointer
on the stack. -/
theorem deleteGuard {f L : Nat} {E x : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68) (hE : E = 0)
    (blank : Edit.editKeyBytes s = List.replicate 192 0) (none : Edit.sliceLen s 292 = 0)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 1024 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 12000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ m g, mword m 64 = Nat.toB256 (f + 640) → f + 640 ≤ m.size → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 12000 →
      Reaches prog s (St b (Nat.toB256 f :: E :: x :: (args s ++ tag :: S)) m g) t_11c3_c20 P) :
    Reaches prog s (St b (E :: x :: (args s ++ tag :: S)) M G) t_10fa_c87 P := by
  subst hE
  have push := fork.rules_push0
  have hcm := calc_mono hM
  simp only [args, List.cons_append, List.nil_append]
  unfold t_10fa_c87
  fpay 31
  fwalk 2
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 18
  fwalk 3
  wr (f)
  have z0 : mword Mw f = Nat.toB256 0 := vk.trans (by wv)
  fpay 25
  fwalk 5
  wr (f + 32)
  carry z0 f
  have z1 : mword Mw (f + 32) = Nat.toB256 0 := vk.trans (by wv)
  fpay 25
  fwalk 5
  wr (f + 64)
  carry z0 f
  carry z1 (f + 32)
  have z2 : mword Mw (f + 64) = Nat.toB256 0 := vk.trans (by wv)
  fpay 25
  fwalk 5
  wr (f + 96)
  carry z0 f
  carry z1 (f + 32)
  carry z2 (f + 64)
  have z3 : mword Mw (f + 96) = Nat.toB256 0 := vk.trans (by wv)
  fpay 25
  fwalk 5
  wr (f + 128)
  carry z0 f
  carry z1 (f + 32)
  carry z2 (f + 64)
  carry z3 (f + 96)
  have z4 : mword Mw (f + 128) = Nat.toB256 0 := vk.trans (by wv)
  fpay 28
  fwalk 6
  wr (f + 160)
  carry z0 f
  carry z1 (f + 32)
  carry z2 (f + 64)
  carry z3 (f + 96)
  carry z4 (f + 128)
  have z5 : mword Mw (f + 160) = Nat.toB256 0 := vk.trans (by wv)
  have bk : Edit.MemoryKey Mw f (fun _ => 0) := ⟨z0, z1, z2, z3, z4, z5⟩
  clear z0 z1 z2 z3 z4 z5
  fpay 29
  fwalk 3
  refine Reaches.branchTo_cases (g := t_1182_c19) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exact absurd rfl h
  try unfold t_1131_c87
  fpay 47
  fwalk 3
  rdfp
  fwalk 6
  try onorm
  refine Reaches.second_eq' (y := Nat.toB256 (f + 224)) (by congr 1; omega) ?_
  refine Reaches.callRet (j := 170) (g := t_46f4_c170) rfl
    (encodeMem_fwd (p := f + 224) (k := f) (f := f + 192) fork hLb wf fp al hL hM (by omega) (by omega)
      (by omega) (by omega) (by omega) (by slen) (by omega)) RetQ.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, hx1, hsz1, af1, kp1, -, hg1⟩ := r
  cases e1
  subst hx1
  obtain ⟨m1', g1', eq1, enc1, -, -⟩ := Edit.eventKey (f := f + 224) (ptr := f) (fields := fun _ => 0) wf lo
    (by omega) (by omega) bk ⟨by decide, by decide, by decide, by decide⟩ run
  clear run
  have hm1 := St.memory_inj eq1
  have hg1' := St.gas_inj eq1
  rw [St.restack eq1]
  subst hm1 hg1'
  clear eq1
  rw [blankBytes] at enc1
  have fp : mword m1 64 = Nat.toB256 (f + 192) := (kp1 64 (by omega)).trans fp
  have wf := af1.wf
  have al := af1.al
  have hM := af1.cap
  have gr1 := af1.grow
  have hcm := calc_mono hM
  try unfold t_1142_c87
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f + 192)
  have l1 : mword Mw (f + 192) = Nat.toB256 192 := vk.trans (by wv)
  have keepA : ∀ j, f + 224 ≤ j → j + 32 ≤ f + 224 + 32 * 6 → mword Mw j = mword m1 j :=
    fun j h1 h2 => kk j (Or.inr (by omega))
  fpay 16
  fwalk 2
  wrfp (f + 416)
  carry l1 (f + 192)
  replace keepA : ∀ j, f + 224 ≤ j → j + 32 ≤ f + 224 + 32 * 6 → mword Mw j = mword m1 j :=
    fun j h1 h2 => (kk j (Or.inr (by omega))).trans (keepA j h1 h2)
  have hb : (Mw.read (f + 224) 192).1 = toU8 (List.replicate 192 0) := by
    rw [show (192 : Nat) = 32 * 6 from rfl, read_keep 6 (f + 224) keepA]
    exact enc1
  clear keepA
  fpay 360
  fwalk 1
  rd (f + 192)
  rw [l1]
  fwalk 3
  kc (f + 224) 192 66
  rw [hb]
  fwalk 2
  rdfp
  fwalk 6
  try onorm
  refine Reaches.second_eq' (y := Nat.toB256 (f + 448)) (by congr 1; omega) ?_
  refine Reaches.callRet (j := 134) (g := t_475d_c134) rfl
    (encodeCd_fwd (p := f + 448) (f := f + 416) fork fits hLb wf fp al hL hM (by omega) (by omega)
      (by omega) (by omega) (by slen) (by omega)) RetQ.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, hsz2, af2, kp2, -, hg2⟩ := r
  cases e2
  subst hx2
  rw [show f + 448 = 32 + (f + 416) by omega] at run
  obtain ⟨m2', g2', eq2, -, -, enc2⟩ := Edit.calldataEncoding (f := f + 416) (n := 0)
    ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have hm2 := St.memory_inj eq2
  have hg2' := St.gas_inj eq2
  rw [St.restack eq2]
  subst hm2 hg2'
  clear eq2
  rw [blank, show f + 416 + 32 = f + 448 by omega] at enc2
  have fp : mword m2 64 = Nat.toB256 (f + 416) := (kp2 64 (by omega)).trans fp
  have wf := af2.wf
  have al := af2.al
  have hM := af2.cap
  have gr2 := af2.grow
  have hcm := calc_mono hM
  try unfold t_1169_c87
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f + 416)
  have l2 : mword Mw (f + 416) = Nat.toB256 192 := vk.trans (by wv)
  have keepB : ∀ j, f + 448 ≤ j → j + 32 ≤ f + 448 + 32 * 6 → mword Mw j = mword m2 j :=
    fun j h1 h2 => kk j (Or.inr (by omega))
  fpay 16
  fwalk 2
  wrfp (f + 640)
  carry l2 (f + 416)
  replace keepB : ∀ j, f + 448 ≤ j → j + 32 ≤ f + 448 + 32 * 6 → mword Mw j = mword m2 j :=
    fun j h1 h2 => (kk j (Or.inr (by omega))).trans (keepB j h1 h2)
  have hn : (Mw.read (f + 448) 192).1 = toU8 (List.replicate 192 0) := by
    rw [show (192 : Nat) = 32 * 6 from rfl, read_keep 6 (f + 448) keepB]
    exact enc2
  clear keepB
  fpay 348
  fwalk 1
  rd (f + 416)
  rw [l2]
  fwalk 3
  kc (f + 448) 192 66
  rw [hn]
  fwalk 2
  try unfold t_1182_c19
  fwalk 3
  refine Reaches.branchTo_cases (g := t_118c_c20) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    apply h
    onorm
  try unfold t_1188_c19
  fpay 38
  fwalk 4
  try unfold t_118c_c20
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    rw [none] at h
    revert h
    onorm
    decide
  try unfold t_11c3_c20
  exact k _ _ fp (by omega) (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) (by omega)

/-- `emit Written(target, 0, next)` (blocks 12ad and 12f2) and the jump to
join 23. -/
theorem deleteEvent_fwd {f L : Nat} {bk E x : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (fits : Edit.Fits s 68)
    (ht : cdw s 36 < 2^128)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 6000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ m g, After L M m → G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 6000 →
      Reaches prog s (St (b.addLog (Edit.deletedLog s)) (E :: x :: (args s ++ tag :: S)) m g) t_13d5_c23 P) :
    Reaches prog s (St b (bk :: E :: x :: (args s ++ tag :: S)) M G) t_12ad_c21 P := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have shifts := fork.rules_shifts
  have cl : gLog + gLogdata * 192 + gLogtopic * 3 = 3036 := by decide
  have htm : 340282366920938463463374607431768211455 &&& cdw s 36 = cdw s 36 := by
    rw [mask128, Nat.mod_eq_of_lt ht]
  simp only [args, List.cons_append, List.nil_append]
  unfold t_12ad_c21
  fpay 59
  fwalk 10
  rdfp
  fwalk 4
  try onorm
  refine Reaches.callRet (j := 134) (g := t_475d_c134) rfl
    (encodeCd_fwd (p := f) (f := f) fork fits hLb wf fp al hL hM hf (Nat.le_refl _) lo fin (by slen) (by omega))
    RetQ.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, hx1, hsz1, af1, kp1, -, hg1⟩ := r
  cases e1
  subst hx1
  obtain ⟨m1', g1', eq1, -, -, enc⟩ := Edit.calldataAt (f := f) (n := 0) ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hm1 := St.memory_inj eq1
  have hg1' := St.gas_inj eq1
  rw [St.restack eq1]
  subst hm1 hg1'
  clear eq1
  have fp : mword m1 64 = Nat.toB256 f := (kp1 64 (by omega)).trans fp
  have wf := af1.wf
  have al := af1.al
  have hM := af1.cap
  have gr1 := af1.grow
  have hcm := calc_mono hM
  try unfold t_12f2_c21
  fpay 29
  fwalk 2
  rdfp
  fwalk 4
  refine Reaches.log3D (i' := f) (sz' := 192) hstatic (by onorm) (by onorm; omega) al (by omega)
    (by omega) fun g7 eq7 => ?_
  rw [enc]
  fpay 41
  fwalk 2
  refine Reaches.jump (g := t_13d5_c23) rfl ?_
  have hlog : (⟨s.currentTarget, [Nat.toB256 0x5f8773c792bf5a134cb253293bd454bb4757afea3728aa474a9648be0ebe0f11,
      Nat.toB256 (cdw s 36), Nat.toB256 0], toU8 (Edit.editKeyBytes s)⟩ : Log) = Edit.deletedLog s := rfl
  rw [htm, hlog]
  exact k _ _ (af1.trans (Nat.le_refl _) (Nat.le_refl _)) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
