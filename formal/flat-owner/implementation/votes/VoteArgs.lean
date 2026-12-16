import FlatV.LiveDecode
import FlatV.SignAbi
import FlatV.LiveBuiltin

/-! The calldata side of both `isValidSignature` overloads, forward: the
`bytes` argument check (entry 167) and the two decoders (114 for
`(bytes32, bytes)`, 110 for `(bytes, bytes)`). Values come from the signature
folder's backward lemmas on the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

set_option hygiene false in
/-- `bad` for the vote decoders. -/
macro "vbad" : tactic => `(tactic| (exfalso; (try onorm at h); (try simp only [sltN, sgtN] at h); (try onorm at h); (try simp only [and128, and128l, and64l, Nat.reducePow] at h); first | done | omega | (split_ifs at h <;> omega) | (simp_all <;> omega) | simp_all))

/-- A return with two words on top, memory unchanged, at most `c` spent. -/
abbrev Leaf2 (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' x y g, o = .returned (St b' (x :: y :: S) M g) ∧ G ≤ g + c

theorem Leaf2.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Leaf2 M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `Leaf2` that also records that no gas was gained. -/
abbrev Leaf2B (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' x y g, o = .returned (St b' (x :: y :: S) M g) ∧ G ≤ g + c ∧ g ≤ G

theorem Leaf2B.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Leaf2B M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `Leaf1` that also records that no gas was gained. -/
abbrev Leaf1B (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' x g, o = .returned (St b' (x :: S) M g) ∧ G ≤ g + c ∧ g ≤ G

theorem Leaf1B.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Leaf1B M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `Ret1` that also records that no gas was gained, counting memory cost. -/
abbrev Ret1B (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c ∧
    g + calculateMemoryGasCost m.size ≤ G + calculateMemoryGasCost M.size

theorem Ret1B.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret1B L c M S G o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `LeafS` that also records that no gas was gained. -/
abbrev LeafSB (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' X g, o = .returned (St b' (X ++ S) M g) ∧ G ≤ g + c ∧ g ≤ G

theorem LeafSB.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : LeafSB M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- A `bytes` argument at calldata offset `a` (entry 167): its length word and
its data lie inside the calldata. -/
theorem bytesArg {a n : Nat} (hn : n < 2^64) (fit : a + 32 ≤ n) (len : cdw s a < 2^64)
    (data : a + 32 + cdw s a ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3c6f_c167 (Leaf2B M S G 400) := by
  have push := fork.rules_push0
  unfold t_3c6f_c167
  fpay 43
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3c7f_c167
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3c96_c167
  fpay 62
  cwalk 15
  refine Reaches.branchTo_cases (g := t_3cad_c77) rfl (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3cad_c77
  fpay 32
  cwalk 6
  exact Reaches.ret ⟨_, _, _, _, rfl, by omega, by omega⟩

/-- The canonical layouts: the bytes32 overload with the envelope at offset 64,
the bytes overload with the 66-byte data at offset 64 and the envelope at 192. -/
def Layout (s : Sevm) : Prop :=
  (cdw s 0 / 2^224 = 0x1626ba7e ∧ cdw s 36 = 64) ∨
  (cdw s 0 / 2^224 = 0x20c13b0b ∧ cdw s 4 = 64 ∧ cdw s 36 = 192 ∧ cdw s 68 = 66)

/-- Decoder 114 (`(bytes32, bytes)`). -/
theorem unpack32 (hn : s.data.length < 2^64) (off : cdw s 36 = 64) (len : cdw s 68 < 2^64)
    (span : 100 + cdw s 68 ≤ s.data.length) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 1500 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3cb4_c114
      (LeafSB M S G 1500) := by
  have push := fork.rules_push0
  unfold t_3cb4_c114
  fpay 48
  cwalk 11
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3cc6_c114
  fpay 59
  cwalk 14
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3ce3_c114
  fpay 37
  cwalk 7
  try onorm
  rw [off]
  refine Reaches.callRet (j := 167) (g := t_3c6f_c167) rfl
    (bytesArg (a := 68) hn (by omega) len (by omega) fork (by slen) (by omega)) Leaf2B.ret fun D r _ => ?_
  obtain ⟨_, _, _, _, e1, _, _⟩ := r
  cases e1
  try unfold t_3cef_c114
  fpay 47
  cwalk 12
  exact Reaches.ret ⟨_, [_, _, _], _, rfl, by omega, by omega⟩

/-- Decoder 110 (`(bytes, bytes)`). -/
theorem unpack66 (hn : s.data.length < 2^64) (first : cdw s 4 = 64) (off : cdw s 36 = 192)
    (plen : cdw s 68 = 66) (len : cdw s 196 < 2^64)
    (span : 228 + cdw s 196 ≤ s.data.length) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 2500 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3e5f_c110
      (LeafSB M S G 2500) := by
  have push := fork.rules_push0
  unfold t_3e5f_c110
  fpay 50
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3e72_c110
  fpay 42
  cwalk 8
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3e88_c110
  fpay 37
  cwalk 7
  try onorm
  rw [first]
  refine Reaches.callRet (j := 167) (g := t_3c6f_c167) rfl
    (bytesArg (a := 68) hn (by omega) (by omega) (by omega) fork (by slen) (by omega)) Leaf2B.ret
    fun D r _ => ?_
  obtain ⟨_, _, _, _, e1, _, _⟩ := r
  cases e1
  try unfold t_3e94_c110
  fpay 63
  cwalk 16
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · vbad
  try unfold t_3eb3_c110
  fpay 37
  cwalk 7
  try onorm
  rw [off]
  refine Reaches.callRet (j := 167) (g := t_3c6f_c167) rfl
    (bytesArg (a := 196) hn (by omega) len (by omega) fork (by slen) (by omega)) Leaf2B.ret fun D r _ => ?_
  obtain ⟨_, _, _, _, e2, _, _⟩ := r
  cases e2
  try unfold t_3ebf_c110
  fpay 44
  cwalk 11
  exact Reaches.ret ⟨_, [_, _, _, _], _, rfl, by omega, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
