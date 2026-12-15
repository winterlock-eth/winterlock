import FlatV.VoteSplitWords

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Sign
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag u v w x : B256} {S : List B256}

def rest (s : Sevm) := Sign.start s + Sign.proofLen s

def result (s : Sevm) (S : List B256) : List B256 :=
  Nat.toB256 (Sign.size s - rest s) :: Nat.toB256 (Sign.pos s + rest s) ::
  Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
  Nat.toB256 (kind s) :: Nat.toB256 (Sign.row s) :: S

private theorem proofSlice (fork : CoveredFork s.benvStat.fork) (hs : Sign.size s < 2^64)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s) (stack : S.length ≤ 24) :
    SFunc.RunExact prog s (St b (Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.start s) ::
      u :: v :: w :: x :: Nat.toB256 (kind s) :: Nat.toB256 (Sign.row s) ::
      Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: tag :: S) M (G+467))
      t_23f0_c42 (.returned (St b (result s S) M G)) := by
  owalk 8
  refine rx_callRet rfl (plus (x := Sign.start s) (y := Sign.proofLen s)
    (by wroom) (by omega)) ?_
  owalk 8
  refine rx_callRet rfl (cut (ptr := Sign.pos s) fork (by wroom) (Nat.le_add_right _ _)
    fits hs) ?_
  rw [Nat.add_sub_cancel_left]
  owalk 12
  refine rx_callRet rfl (plus (x := Sign.start s) (y := Sign.proofLen s)
    (by wroom) (by omega)) ?_
  owalk 6
  refine rx_callRet rfl (cut (ptr := Sign.pos s) fork (by wroom) fits
    (le_refl _) hs) ?_
  owalk 15
  exact rx_ret

theorem splitTail (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (limit : Sign.proofLen s ≤ 32768)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s) (stack : S.length ≤ 24) :
    SFunc.RunExact prog s (St b (Nat.toB256 (Sign.start s) :: Nat.toB256 0 ::
      u :: v :: w :: x :: Nat.toB256 (kind s) :: Nat.toB256 (Sign.row s) ::
      Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: tag :: S) M (G+783))
      t_23b7_c42 (.returned (St b (result s S) M G)) := by
  have push := fork.rules_push0
  have lo := (start_bounds s).1
  have mask : (Bytes.toB256 [255,255] &&& Nat.toB256 (Sign.start s)) = Nat.toB256 (Sign.start s) := by
    unfold Sign.start
    split <;> decide
  owalk 2
  refine rx_and mask (by wroom) ?_
  owalk 9
  refine rx_callRet rfl (minus (by wroom) lo (by omega)) ?_
  owalk 7
  refine rx_callRet rfl (cut (ptr := Sign.pos s) fork (by wroom) (Nat.sub_le _ _)
    (by omega) hs) ?_
  rw [Nat.sub_sub_self lo]
  owalk 4
  refine rx_callRet rfl (word (ptr := Sign.pos s + (Sign.start s - 32))
    (by wroom) (by omega)) ?_
  rw [← Sign.proofLen]
  owalk 8
  refine rx_bs ?_ (proofSlice fork hs fits stack)
  onorm
  omega

end Blanc.Lift.FlatSafeOwner.Live.Vote
