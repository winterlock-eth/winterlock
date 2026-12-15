import FlatV.CatalogBeginArg
import FlatV.LiveActiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad limit G : Nat} {tag : B256}
    {S : List B256}

theorem rest (size : M.size = f+64+pad)
    (hi : f≤40000) (af : (f+pad)%32=0) (small : pad<32)
    (bit : cdw s 196 ≤ 1) (stack : S.length ≤ 24) (gas : 2500 ≤ G) (spent : limit ≤ G+3500) :
    Reaches prog s (St b (Nat.toB256 (cdw s 100) :: Nat.toB256 f :: Nat.toB256 0 ::
      Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S) M G) t_2fdb_c134
      (fun o => ∃ (m : Mem) (g : Nat), o = .returned (St b (Nat.toB256 f :: S) m g) ∧
        limit ≤ g+6000 ∧ m.size = f+192+pad) := by
  fpay 25
  fwalk 4
  rowMove size -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 40
  fwalk 8
  rowMove a3 -> a4 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 40
  fwalk 8
  rowMove a4 -> a5 atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 120
  fwalk 7
  rw [show Sevm.dataWord s (Nat.toB256 36 + Bytes.toB256 [160]) = Nat.toB256 (cdw s 196) by onorm]
  fby rx_callRet rfl (boolArg bit (by wroom))
  fwalk 4
  rowMove a5 -> a6 atIndex (f+160) withSize (f+192+pad) padding pad
  fpay 25
  fby row_swap4
  fby row_swap3
  fby rx_pop
  fby rx_pop
  fby rx_pop
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,rfl,?_,a6⟩; omega

end Blanc.Lift.FlatSafeOwner.Live.Catalog
