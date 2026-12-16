import FlatV.SignEncode

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {s : Sevm} {b d : Devm} {M : Mem} {f x y fe G asked idx : Nat} {tag n : B256} {S : List B256}

/-- The compiled approval digest binds the complete six-word vote and the signing row's stamp, as
`rowAt` returned it, to this chain, member and plan. The run continues at the call to `_verify` with the
digest on the stack. -/
theorem approval (fork : CoveredFork s.benvStat.fork) (frame : Held M f x y fe (rowView s b (row s)))
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_2e20_c60 (.done (.returned d))) :
    ∃ a m g fe', a.state = b.state ∧ Room m fe' 90752 ∧ fe ≤ fe' ∧ Keeps M m fe ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 (approvalDigest s b asked n) :: Nat.toB256 y ::
        Nat.toB256 11985 :: Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
        Nat.toB256 f :: tag :: S) m g) t_2ec9_c60 (.done (.returned d)) :=
  encode fork frame vote hr hk p

end Blanc.Lift.FlatSafeOwner.Sign
