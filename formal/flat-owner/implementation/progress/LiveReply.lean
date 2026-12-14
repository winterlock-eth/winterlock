import FlatV.LiveCap
import FlatV.LiveVerifier

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
    {x y z a b₁ c d e f h tag : B256} {S : List B256}

theorem reply (fork : CoveredFork s.benvStat.fork)
    (ok : b.returnData = toU8 (be 32 1)) (size : 32 ≤ M.size)
    (aligned : M.size%32=0) (one : mword M 0 = 1) (room : S.length ≤ 40) :
    SFunc.RunExact prog s (St b
      (1 :: x :: y :: z :: a :: b₁ :: c :: d :: e :: f :: h :: tag :: S) M (G+68))
      (tailAt 38 t_22c8_c40) (.returned (St b (Nat.toB256 1 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 2
  refine rx_mloadN (i' := 0) rfl rfl aligned (by omega) one (by wroom) ?_
  owalk 3
  rw [ok]
  owalk 19
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live
