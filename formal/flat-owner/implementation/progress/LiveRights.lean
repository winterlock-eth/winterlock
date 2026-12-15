import FlatV.LiveEnabled
import FlatV.RowLaw

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {s : Sevm} {b u d : Devm} {z f n G : Nat} {M : Mem}
    {tag t w : B256} {S : List B256} {r : RowData} {o : Outcome}

theorem rights (frame : RowFrame M f n r) (inside : f+320 ≤ M.size)
    (aligned : M.size % 32 = 0) (bit : r.rights.testBit 0 = true)
    (room : S.length ≤ 36)
    (active : SFunc.RunExact prog s (St b (Nat.toB256 r.id :: Nat.toB256 4846 ::
      Nat.toB256 (f+128) :: w :: tag :: S) M G) t_0fde_c54 (.returned d))
    (tail : SFunc.RunExact prog s d t_12ee_c89 o) :
    SFunc.RunExact prog s (St b (Nat.toB256 f :: t :: w :: tag :: S) M (G+74)) t_12d0_c89 o := by
  have end' := frame.room.high
  have low : f < 2^256 := by omega
  have key : f+128 < 2^256 := by omega
  have atMask : (Nat.toB256 (f+128) + Bytes.toB256 [160]).toNat = f+288 := by
    onorm
  have nz : B256.eqCheck (Bytes.toB256 [1] &&& Nat.toB256 r.rights) 0 = 0 := by
    unfold B256.eqCheck
    exact ite_eq_right ((manage_bit _).mpr bit)
  ostep
  refine rx_mloadN (i' := f) (v := Nat.toB256 (f+128)) (by rw [toNat_toB256',Nat.mod_eq_of_lt low])
    rfl aligned (by omega) frame.ptr (by wroom) ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 r.rights) atMask rfl aligned (by omega)
    frame.rights (by wroom) ?_
  owalk 5
  refine rx_iszero nz (by wroom) ?_
  owalk 2
  refine rx_btz rfl ?_
  owalk 2
  refine rx_mloadN (i' := f+128) (v := Nat.toB256 r.id) (by rw [toNat_toB256',Nat.mod_eq_of_lt key])
    rfl aligned (by omega) frame.id (by wroom) ?_
  owalk 3
  exact rx_callRet rfl active tail

theorem manager_return (room : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 1 :: t :: w :: tag :: S) M (G+34)) t_12ee_c89
      (.returned (St b S M G)) := by
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 3
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live
