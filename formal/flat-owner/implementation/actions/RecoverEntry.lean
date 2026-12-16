import FlatV.LiveDecode
import FlatV.ResetFront

/-! Forward walks of `reset`'s argument decoding (entry 108, with the head check of
the four-word `Plan` struct, entry 176) for well-formed calldata. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Well-formed `reset(uint128,(uint64,uint128,bytes32,bytes32),(uint64,bytes),(uint64,bytes))`
calldata: the head words in range, both `Signed` structs, their deadlines and proof slices
inside calldata shorter than 2^64 bytes. Trailing bytes are allowed. -/
structure ResetShape (s : Sevm) : Prop where
  size : s.data.length < 2^64
  head : 228 ≤ s.data.length
  signer : cdw s 4 < 2^128
  era : cdw s 36 < 2^64
  row : cdw s 68 < 2^128
  releaseOffset : cdw s 164 < 2^64
  acceptOffset : cdw s 196 < 2^64
  releaseStruct : Reset.releasePos s + 64 ≤ s.data.length
  releaseDeadline : cdw s (Reset.releasePos s) < 2^64
  releaseProof : Reset.releasePos s + cdw s (Reset.releasePos s + 32) + 32 ≤ s.data.length
  releaseEnd : Reset.releasePos s + cdw s (Reset.releasePos s + 32) + 32 +
    cdw s (Reset.releasePos s + cdw s (Reset.releasePos s + 32)) ≤ s.data.length
  acceptStruct : Reset.acceptPos s + 64 ≤ s.data.length
  acceptDeadline : cdw s (Reset.acceptPos s) < 2^64
  acceptProof : Reset.acceptPos s + cdw s (Reset.acceptPos s + 32) + 32 ≤ s.data.length
  acceptEnd : Reset.acceptPos s + cdw s (Reset.acceptPos s + 32) + 32 +
    cdw s (Reset.acceptPos s + cdw s (Reset.acceptPos s + 32)) ≤ s.data.length

/-- The head check of the four-word calldata struct `Plan` (entry 176). -/
theorem structFour_fwd {a n : Nat} (hn : n < 2^64) (fit : a + 128 ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3dc9_c176 (Leaf1 M S G 200) := by
  have push := fork.rules_push0
  unfold t_3dc9_c176
  fpay 44
  cwalk 9
  refine Reaches.branchTo_cases (g := t_0cf1_c15) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_0cf1_c15
    fpay 29
    cwalk 5
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- `reset`'s decoder (entry 108) passes on well-formed calldata. -/
theorem decode (shape : ResetShape s) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 2500 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3dd9_c108
      (LeafS M S G 2500) := by
  have push := fork.rules_push0
  have hl := shape.size
  have hh := shape.head
  have r1 := shape.releaseOffset
  have r2 := shape.acceptOffset
  have rs := shape.releaseStruct
  have as := shape.acceptStruct
  unfold Reset.releasePos at rs
  unfold Reset.acceptPos at as
  unfold t_3dd9_c108
  fpay 50
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3dec_c108
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) shape.signer (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_3df5_c108
  fpay 42
  cwalk 9
  try onorm
  refine Reaches.callRet (j := 176) (g := t_3dc9_c176) rfl
    (structFour_fwd (a := 36) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_3e04_c108
  fpay 53
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3e1f_c108
  fpay 37
  cwalk 7
  try onorm
  refine Reaches.callRet (j := 166) (g := t_3d3a_c166) rfl
    (struct_fwd (a := 4 + cdw s 164) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_3e2b_c108
  fpay 55
  cwalk 13
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3e47_c108
  fpay 37
  cwalk 7
  try onorm
  refine Reaches.callRet (j := 166) (g := t_3d3a_c166) rfl
    (struct_fwd (a := 4 + cdw s 196) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_3e53_c108
  fpay 45
  cwalk 11
  exact Reaches.ret ⟨_, [_, _, _, _], _, rfl, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
