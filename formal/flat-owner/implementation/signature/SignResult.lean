import FlatV.SignQuery
import FlatV.SignVerify

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b u c d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The digest a vote signs, read on state `b`. -/
def signedDigest (s : Sevm) (b : Devm) :=
  approvalDigest s b (asked s) (voteNonce s)

/-- `_verify` accepted the vote. `a` is the state the vote read its row on and called `_verify`
in: the entry's storage, and every account with code keeps it (the nonce or `VERSION()` call came
first). The key words at `y` are that row's, and `_verify` accepted them with the approval digest of
that state, the index and the envelope's proof slice: the profile is admitted and not retired, and
either the built-in check passed in place or the configured profile's adapter answered true
(`VerifyAt`). -/
def Accepted (s : Sevm) (b : Devm) (idx : Nat) : Prop :=
  ∃ (a : Devm) (m : Mem) (x y fe : Nat), a.getStor = b.getStor ∧ CodeKept b a ∧
    RowAt m 128 fe x y (voter s a) ∧
    VerifiedAt s a m y (signedDigest s a) idx (Nat.toB256 (proofPtr s)) (Nat.toB256 (proofLen s))

theorem checked {f x y fe idx : Nat} (fork : CoveredFork s.benvStat.fork) (hr : row s < 2^128)
    (hk : kind s ≤ 2) (same : u.getStor = b.getStor) (kept : CodeKept b u) (sc : c.state = u.state)
    (frame : Held M f x y fe (rowView s u (row s))) (vote : VoteAt s M f (asked s) (voteNonce s))
    (p : SFunc.RunCut prog s [] (St c (Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_2e20_c60 (.done (.returned d))) :
    Space d.memory 32 ∧ Accepted s b idx := by
  rw [← rowView_state sc] at frame
  obtain ⟨a,m,sa,key,ver,_,_,space,_⟩ := verify fork frame vote hr hk p
  have su : a.state = u.state := sa.trans sc
  have lo := key.lo
  refine ⟨space,a,m,x,y,fe,(getStor_of_state su).trans same,
    fun z hz => (getCode_of_state su z).trans (kept z hz),?_,?_⟩
  · rw [voter, rowView_state sa]
    exact key.widen (by omega) (Nat.le_refl _)
  · unfold signedDigest
    rw [approvalDigest_state sa]
    exact ver

end Blanc.Lift.FlatSafeOwner.Sign
