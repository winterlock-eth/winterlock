import FlatV.VoteSplitTail

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Sign
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem header (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hr : Sign.row s < 2^128)
    (hk : Sign.kind s ≤ 2) (room : S.length ≤ 40) :
    SFunc.RunExact prog s (St b (Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.pos s+64) ::
      tag :: S) M (G+214)) t_3923_c156
      (.returned (St b (Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 7
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 64)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (rowWord (off := Sign.pos s) (by wroom) (by omega) hr) ?_
  owalk 8
  rw [show Bytes.toB256 [32] = Nat.toB256 32 from rfl,add_eq]
  refine rx_callRet rfl (byte (off := Sign.pos s+32) (by wroom) (by omega) ?_) ?_
  · unfold Sign.kind at hk; omega
  owalk 8
  exact rx_ret

private def cost (s : Sevm) := if Sign.kind s = 2 then 863 else 873

private theorem branch {u v w x y z : B256} (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64) (hk : Sign.kind s ≤ 2)
    (limit : Sign.proofLen s ≤ 32768)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s) (stack : S.length ≤ 24) :
    SFunc.RunExact prog s (St b (Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) ::
      u :: v :: w :: x :: y :: z :: Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: tag :: S)
      M (G+cost s)) t_2490_c145 (.returned (St b (result s S) M G)) := by
  have push := fork.rules_push0
  have go := splitTail (G := G) (b := b) (M := M) (tag := tag)
    (u := u) (v := v) (w := w) (x := x) fork hp hs limit fits stack
  rw [cost]
  by_cases msg : Sign.kind s = 2
  · rw [ite_eq_left msg]
    owalk 13
    refine rx_bs ?_ ?_
    · rw [msg]; decide
    owalk 8
    refine rx_bs ?_ ?_
    · rw [msg]; decide
    owalk 2
    rw [Sign.start,ite_eq_left msg] at go
    exact go
  rw [ite_eq_right msg]
  owalk 13
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 8
  refine rx_bz ?_ ?_
  · onorm
    rw [mask8]
    omega
  owalk 2
  rw [Sign.start,ite_eq_right msg] at go
  exact rx_jump rfl go

/-- An in-bounds header and proof split off exactly the proof bytes.
The evidence is the remaining suffix in both the message and transaction formats. -/
theorem split (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (row : Sign.row s < 2^128) (kind : Sign.kind s ≤ 2)
    (limit : Sign.proofLen s ≤ 32768)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s) (stack : S.length ≤ 24) (gas : 10000 ≤ G) :
    ∃ gas evidenceLen evidencePtr, G ≤ gas+10000 ∧ gas ≤ G ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: tag :: S)
        M G) t_2470_c145 (.returned (St b (evidenceLen :: evidencePtr ::
          Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
          Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: S) M gas)) := by
  have push := fork.rules_push0
  have start : 128 ≤ Sign.start s := by unfold Sign.start; split <;> decide
  have fee : cost s ≤ 873 := by unfold cost; split <;> decide
  let g := G-(cost s+382)
  refine ⟨g,Nat.toB256 (Sign.size s - rest s),Nat.toB256 (Sign.pos s + rest s),
    by unfold g; omega,by unfold g; omega,?_⟩
  rw [show G = g + cost s + 382 by unfold g; omega]
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 9
  refine rx_callRet rfl (cut (ptr := Sign.pos s) (a := 0) (z := 64) fork
    (by wroom) (by decide) (by omega) hs) ?_
  owalk 8
  rw [add_eq,Nat.add_zero]
  refine rx_callRet rfl (header fork hp row kind (by wroom)) ?_
  exact branch fork hp hs kind limit fits stack

end Blanc.Lift.FlatSafeOwner.Live.Vote
