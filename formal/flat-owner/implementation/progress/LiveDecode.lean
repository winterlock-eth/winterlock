import FlatV.LiveExt
import FlatV.RetireDecode
import FlatV.RetireSlice

/-! The calldata side of `retireGroup`: argument checks (entries 160, 163, 166),
the ABI decoder (92), `signed.deadline` (88), `signed.proof` (121) and the
checked `uint64` increment (173). Each returns with memory unchanged; values
come from shared's backward lemmas on the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem rx_slt {fs : List SFunc} {x y v : B256} {f : SFunc} {o : Outcome}
    (hv : B256.sltCheck x y = v) (room : S.length < 1024)
    (tail : SFunc.RunExact fs s (St b (v :: S) M G) f o) :
    SFunc.RunExact fs s (St b (x :: y :: S) M (G+3)) (.next (.reg .slt) f) o :=
  rx_binary (fn := B256.sltCheck) (c := gVerylow) (by rintro ⟨⟩) (fun _ => rfl) hv room tail

theorem rx_sgt {fs : List SFunc} {x y v : B256} {f : SFunc} {o : Outcome}
    (hv : B256.sgtCheck x y = v) (room : S.length < 1024)
    (tail : SFunc.RunExact fs s (St b (v :: S) M G) f o) :
    SFunc.RunExact fs s (St b (x :: y :: S) M (G+3)) (.next (.reg .sgt) f) o :=
  rx_binary (fn := B256.sgtCheck) (c := gVerylow) (by rintro ⟨⟩) (fun _ => rfl) hv room tail

theorem sltv (x y : B256) :
    B256.sltCheck x y = if (x.toNat + 2^255) % 2^256 < (y.toNat + 2^255) % 2^256 then 1 else 0 := by
  unfold B256.sltCheck
  simp only [slt_offset]

theorem sgtv (x y : B256) :
    B256.sgtCheck x y = if (y.toNat + 2^255) % 2^256 < (x.toNat + 2^255) % 2^256 then 1 else 0 := by
  unfold B256.sgtCheck B256.Sgt
  simp only [slt_offset]

set_option hygiene false in
/-- `gwalk` that also takes `CALLDATASIZE`, `SLT` and `SGT`. -/
macro "cwalk " n:num : tactic => `(tactic| iterate $n
  refine Reaches.back (fun _ h => by
    first | ostep | refine rx_not rfl (by wroom) ?_ | refine rx_div rfl (by wroom) ?_ | refine rx_calldatasize (by wroom) ?_ | refine rx_slt rfl (by wroom) ?_ | refine rx_sgt rfl (by wroom) ?_
    exact h) ?_)

theorem sltN (x y : Nat) : (Nat.toB256 x ±<? Nat.toB256 y) =
    Nat.toB256 (if (x % 2^256 + 2^255) % 2^256 < (y % 2^256 + 2^255) % 2^256 then 1 else 0) := by
  rw [sltv, toNat_toB256', toNat_toB256']
  split <;> rfl

theorem sgtN (x y : Nat) : (Nat.toB256 x ±>? Nat.toB256 y) =
    Nat.toB256 (if (y % 2^256 + 2^255) % 2^256 < (x % 2^256 + 2^255) % 2^256 then 1 else 0) := by
  rw [sgtv, toNat_toB256', toNat_toB256']
  split <;> rfl

theorem and64l (x : Nat) : 18446744073709551615 &&& x = x % 2^64 := by
  rw [Nat.and_comm]; exact and_64 x

theorem and128l (x : Nat) : 340282366920938463463374607431768211455 &&& x = x % 2^128 := by
  rw [Nat.and_comm]; exact and128 x

set_option hygiene false in
/-- Close an arm that contradicts the calldata premises. -/
macro "bad" : tactic => `(tactic| (exfalso; (try onorm at h); (try simp only [sltN, sgtN] at h); (try onorm at h); (try simp only [and128, and128l, and64l, Nat.reducePow] at h); first | done | omega | (split_ifs at h <;> omega) | (simp_all <;> omega) | simp_all))

/-- A return with words `X` pushed, memory unchanged, at most `c` spent. -/
abbrev LeafS (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' X g, o = .returned (St b' (X ++ S) M g) ∧ G ≤ g + c

theorem LeafS.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : LeafS M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

theorem arg128_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^128) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3cfc_c160 (Leaf1 M S G 200) := by
  unfold t_3cfc_c160
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

theorem arg64_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^64) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3fbf_c163 (Leaf1 M S G 200) := by
  unfold t_3fbf_c163
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

theorem struct_fwd {a n : Nat} (hn : n < 2^64) (fit : a + 64 ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3d3a_c166 (Leaf1 M S G 200) := by
  have push := fork.rules_push0
  unfold t_3d3a_c166
  fpay 44
  cwalk 9
  refine Reaches.branchTo_cases (g := t_0cf1_c15) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_0cf1_c15
    fpay 29
    cwalk 5
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- Well-formed `retireGroup(uint128,uint64,Signed,uint128)` calldata: the
argument words in range, the struct and its proof inside the calldata. -/
structure RetireShape (s : Sevm) : Prop where
  size : s.data.length < 2^64
  head : 132 ≤ s.data.length
  signer : cdw s 4 < 2^128
  group : cdw s 36 < 2^64
  offset : cdw s 68 < 2^64
  survivor : cdw s 100 < 2^128
  struct : signedPos s + 64 ≤ s.data.length
  deadline : cdw s (signedPos s) < 2^64
  proofOffset : signedPos s + cdw s (signedPos s + 32) + 32 ≤ s.data.length
  proofEnd : slicePos s + 32 + cdw s (slicePos s) ≤ s.data.length

theorem decode_fwd (shape : RetireShape s) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 2000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_41b0_c92
      (LeafS M S G 2000) := by
  have push := fork.rules_push0
  have hl := shape.size
  have hh := shape.head
  have ho := shape.offset
  have hst := shape.struct
  unfold signedPos at hst
  unfold t_41b0_c92
  fpay 50
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_41c3_c92
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) shape.signer (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_41cc_c92
  fpay 39
  cwalk 8
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 36) (by decide) shape.group (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_41da_c92
  fpay 53
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_41f5_c92
  fpay 37
  cwalk 7
  try onorm
  refine Reaches.callRet (j := 166) (g := t_3d3a_c166) rfl
    (struct_fwd (a := 4 + cdw s 68) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_4201_c92
  fpay 41
  cwalk 9
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 100) (by decide) shape.survivor (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_41a5_c92
  fpay 43
  cwalk 10
  exact Reaches.ret ⟨_, [_, _, _, _], _, rfl, by omega⟩

/-- `signed.deadline` (entry 88) at the struct start `a`. -/
theorem deadline_fwd {a : Nat} (ha : a < 2^64) (w : cdw s a < 2^64) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 (a + 32) :: tag :: S) M G) t_4210_c88 (Leaf1 M S G 400) := by
  have push := fork.rules_push0
  unfold t_4210_c88
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4220_c88
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := a) (by omega) w (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_0460_c3
  fpay 31
  cwalk 6
  exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- `signed.proof` (entry 121): the slice of the bytes member at offset word `a + 32`. -/
theorem slice_fwd {a : Nat} (ha : a + 32 ≤ s.data.length) (hl : s.data.length < 2^64)
    (off : a + cdw s (a + 32) + 32 ≤ s.data.length)
    (fits : a + cdw s (a + 32) + 32 + cdw s (a + cdw s (a + 32)) ≤ s.data.length)
    (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 900) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 (a + 32) :: tag :: S) M G) t_440a_c121 (LeafS M S G 400) := by
  have push := fork.rules_push0
  have c1 := cdw_lt s (a + 32)
  have c2 := cdw_lt s (a + cdw s (a + 32))
  unfold t_440a_c121
  fpay 54
  cwalk 13
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_443d_c121
  fpay 53
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4457_c121
  fpay 55
  cwalk 13
  refine Reaches.branchTo_cases (g := t_3cad_c77) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3cad_c77
  fpay 32
  cwalk 6
  exact Reaches.ret ⟨_, [_, _], _, rfl, by omega⟩

/-- Checked `uint64` addition (entry 173). -/
theorem add_fwd {x y : Nat} (no : x % 2^64 + y % 2^64 < 2^64) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M G) t_45df_c173 (Leaf1 M S G 200) := by
  have push := fork.rules_push0
  unfold t_45df_c173
  fpay 60
  cwalk 14
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_0a22_c11
  fpay 29
  cwalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
