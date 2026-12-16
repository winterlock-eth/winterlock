import FlatV.LiveDecode
import FlatV.ConfigCopy

/-! The calldata side of `configure`, forward: the argument checks for an
address (entry 181), a `bool` (162) and the six-word profile head (161), the
decoder (106), the allocation of the memory profile (180) and the ABI copy of
the calldata profile into it (117). Values come from the configure folder's
backward lemmas on the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem mask160r (n : Nat) : n &&& 1461501637330902918203684832716283019655932542975 = n % 2^160 := by
  rw [Nat.and_comm]; exact mask160 n

set_option hygiene false in
/-- `bad` that also knows the address mask. -/
macro "badc" : tactic => `(tactic| (exfalso; (try onorm at h); (try simp only [sltN, sgtN] at h); (try onorm at h); (try simp only [and128, and128l, and64l, mask160, mask160r, Nat.reducePow] at h); first | done | omega | (split_ifs at h <;> omega) | (simp_all <;> omega) | simp_all))

/-- An `address` argument (entry 181). -/
theorem arg160 {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^160) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f19_c181 (Leaf1 M S G 200) := by
  unfold t_3f19_c181
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · badc
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- A `bool` argument (entry 162). -/
theorem boolArg {a : Nat} (ha : a < 2^256) (w : cdw s a < 2) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3d2b_c162 (Leaf1 M S G 200) := by
  unfold t_3d2b_c162
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · badc
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The head check of the six-word calldata profile (entry 161). -/
theorem tuple192 {a n : Nat} (hn : n < 2^64) (fit : a + 192 ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3d1b_c161 (Leaf1 M S G 200) := by
  have push := fork.rules_push0
  unfold t_3d1b_c161
  fpay 44
  cwalk 9
  refine Reaches.branchTo_cases (g := t_0cf1_c15) rfl (fun h => ?_) (fun _ => ?_)
  · badc
  · try unfold t_0cf1_c15
    fpay 29
    cwalk 5
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- Well-formed `configure(uint128,Profile,bool,Signed,uint128)` calldata: the
argument words in range, the `Signed` struct and its proof inside the calldata. -/
structure ConfigShape (s : Sevm) : Prop where
  size : s.data.length < 2^64
  head : 324 ≤ s.data.length
  signer : cdw s 4 < 2^128
  adapter : cdw s 36 < 2^160
  dependency : cdw s 100 < 2^160
  oneTime : cdw s 196 < 2
  enable : cdw s 228 < 2
  offset : cdw s 260 < 2^64
  survivor : cdw s 292 < 2^128
  struct : Config.configSigned s + 64 ≤ s.data.length
  deadline : cdw s (Config.configSigned s) < 2^64
  proofOffset : Config.configSigned s + cdw s (Config.configSigned s + 32) + 32 ≤ s.data.length
  proofEnd : Config.configSigned s + cdw s (Config.configSigned s + 32) + 32 +
    cdw s (Config.configSigned s + cdw s (Config.configSigned s + 32)) ≤ s.data.length

/-- The decoder (entry 106): five head words. -/
theorem decode (shape : ConfigShape s) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 2000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3d4a_c106
      (LeafS M S G 2000) := by
  have push := fork.rules_push0
  have hl := shape.size
  have hh := shape.head
  have ho := shape.offset
  have hst := shape.struct
  unfold Config.configSigned at hst
  unfold t_3d4a_c106
  fpay 52
  cwalk 13
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · badc
  try unfold t_3d5f_c106
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) shape.signer (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_3d68_c106
  fpay 42
  cwalk 9
  refine Reaches.callRet (j := 161) (g := t_3d1b_c161) rfl
    (tuple192 (a := 36) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_3d77_c106
  fpay 39
  cwalk 8
  refine Reaches.callRet (j := 162) (g := t_3d2b_c162) rfl
    (boolArg (a := 228) (by decide) shape.enable (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_3d85_c106
  fpay 53
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · badc
  try unfold t_3da1_c106
  fpay 37
  cwalk 7
  try onorm
  refine Reaches.callRet (j := 166) (g := t_3d3a_c166) rfl
    (struct_fwd (a := 4 + cdw s 260) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_3dad_c106
  fpay 41
  cwalk 9
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 292) (by decide) shape.survivor (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e5, _⟩ := r
  cases e5
  try unfold t_3dbd_c106
  fpay 46
  cwalk 11
  exact Reaches.ret ⟨_, [_, _, _, _, _], _, rfl, by omega⟩

/-- The allocation of a six-word memory struct (entry 180): the free pointer
moves from `f` to `f + 192`, nothing else changes. -/
theorem allocate {f : Nat} (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (big : 96 ≤ M.size) (hf : f + 192 < 2^64)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (tag :: S) M G) t_3ecb_c180 (fun o => ∃ b' m g,
      o = .returned (St b' (Nat.toB256 f :: S) m g) ∧ Mem.Wf m ∧ m.size = M.size ∧
      mword m 64 = Nat.toB256 (f + 192) ∧ (∀ j, 96 ≤ j → mword m j = mword M j) ∧ G ≤ g + 200) := by
  have push := fork.rules_push0
  have hM : M.size ≤ M.size := le_rfl
  unfold t_3ecb_c180
  fpay 63
  fwalk 2
  refine Reaches.mread (i' := 64) (n := _) (by onorm) rfl al (by omega) (by wroom) ?_
  rw [fp]
  fwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    onorm
    split_ifs <;> first | decide | omega
  try unfold t_3f13_c180
  fpay 14
  fwalk 2
  refine Reaches.mstoreP (i' := 64) (L := M.size) (by onorm) al al hM (by omega) (by omega) ?_
  intro Mw gw alw grow inn hMw pot hcmw wfk vk kk top
  have cg := calc_mono grow
  fpay 21
  fwalk 1
  refine Reaches.ret ⟨_, _, _, rfl, wfk wf, by omega, (vk wf).trans (by wv), fun j hj => kk wf j (by omega),
    by omega⟩

/-- `abi.decode` of the calldata profile at 36 into a fresh six-word memory
struct (entry 117): the size check, the allocation, both address checks and the
`bool` check. -/
theorem copy {n f L : Nat} {last : B256} (fork : CoveredFork s.benvStat.fork) (hlast : last = Nat.toB256 n)
    (hn : n < 2^64) (fit : 228 ≤ n)
    (adapter : cdw s 36 < 2^160) (dependency : cdw s 100 < 2^160) (oneTime : cdw s 196 < 2)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 900) (gas : 1300 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 36 :: last :: tag :: S) M G) t_43aa_c117 (Ret1 L 1300 M S G) := by
  subst hlast
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_43aa_c117
  fpay 47
  cwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · badc
  try unfold t_43bb_c117
  fpay 27
  cwalk 4
  refine Reaches.callRet (j := 180) (g := t_3ecb_c180) rfl
    (allocate fork wf fp al (by omega) (by omega) (by slen) (by omega)) (fun o h => by
      obtain ⟨_, _, _, e, _⟩ := h; exact ⟨_, e⟩) fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, wf1, sz1, fp1, keep1, hg1⟩ := r
  cases e1
  have cme : calculateMemoryGasCost m1.size = calculateMemoryGasCost M.size := by rw [sz1]
  have wf := wf1
  have fp := fp1
  have al : m1.size % 32 = 0 := by rw [sz1]; exact al
  have hM : m1.size ≤ L := by rw [sz1]; exact hM
  have hcm := calc_mono hM
  try unfold t_43c4_c117
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (arg160 (a := 36) (by decide) adapter (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_43cd_c117
  fpay 14
  cwalk 2
  wr (f)
  fpay 34
  cwalk 8
  wr (f + 32)
  fpay 33
  cwalk 5
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (arg160 (a := 100) (by decide) dependency (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_43e5_c117
  fpay 20
  cwalk 4
  wr (f + 64)
  fpay 34
  cwalk 8
  wr (f + 96)
  fpay 34
  cwalk 8
  wr (f + 128)
  fpay 33
  cwalk 5
  refine Reaches.callRet (j := 162) (g := t_3d2b_c162) rfl
    (boolArg (a := 196) (by decide) oneTime (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_3fb3_c117
  fpay 20
  cwalk 4
  wr (f + 160)
  fpay 30
  cwalk 5
  ret1

end Blanc.Lift.FlatSafeOwner.Live.Catalog
