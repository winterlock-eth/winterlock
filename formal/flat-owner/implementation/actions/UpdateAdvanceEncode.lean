import FlatV.UpdateAdvanceMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f ptr pad G start : Nat}
    {d c e dig fmt tag : B256} {S : List B256}

private theorem encodeKey (room : Room M f 0) (size : M.size = f+192+pad)
    (hi : f≤79000) (af : (f+pad)%32=0) (small : pad<32)
    (outside : ptr+192 ≤ f) (stack : S.length ≤ 48)
    (gas : 5000 ≤ G) (spent : start ≤ G+5000) :
    Reaches prog s (St b (Nat.toB256 (f+32) :: Nat.toB256 ptr :: d :: c :: e :: dig :: fmt :: tag :: S)
      M G) (tailAt 31 t_378a_c140) (Encoded b start f pad S) := by
  fpay 80
  fwalk 9
  fby rx_mloadN (i' := ptr) (by onorm) size (by omega) (by omega) rfl (by wroom)
  fwalk 1
  headMove size room -> a1 r1 atIndex (f+192) withSize (f+224+pad) padding pad
  fpay 50
  fwalk 3
  fby rx_mloadN (i' := ptr+32) (by onorm) a1 (by omega) (by omega) rfl (by wroom)
  fwalk 3
  headMove a1 r1 -> a2 r2 atIndex (f+224) withSize (f+256+pad) padding pad
  fpay 50
  fwalk 4
  fby rx_mloadN (i' := ptr+64) (by onorm) a2 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  headMove a2 r2 -> a3 r3 atIndex (f+256) withSize (f+288+pad) padding pad
  fpay 50
  fwalk 4
  fby rx_mloadN (i' := ptr+96) (by onorm) a3 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  headMove a3 r3 -> a4 r4 atIndex (f+288) withSize (f+320+pad) padding pad
  fpay 50
  fwalk 4
  fby rx_mloadN (i' := ptr+128) (by onorm) a4 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  headMove a4 r4 -> a5 r5 atIndex (f+320) withSize (f+352+pad) padding pad
  fpay 50
  fwalk 4
  fby rx_mloadN (i' := ptr+160) (by onorm) a5 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  headMove a5 r5 -> a6 r6 atIndex (f+352) withSize (f+384+pad) padding pad
  fpay 70
  fwalk 2
  fby rx_jump (j := 42) (g := t_2465_c42) rfl
  fwalk 10
  onorm
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,?_,a6,r6,rfl⟩
  omega

theorem encodeHeadForAdvance (room : Room M f 0) (size : M.size = f+pad)
    (hi : f≤79000) (af : (f+pad)%32=0) (small : pad<32)
    (outside : ptr+192 ≤ f) (stack : S.length ≤ 48) (gas : 10000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (f+32) :: Nat.toB256 ptr :: d :: c :: e :: dig :: fmt :: tag :: S)
      M G) t_378a_c140 (Encoded b G f pad S) := by
  fpay 40
  fwalk 3
  headMove size room -> a1 r1 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 40
  fwalk 4
  fby rx_swap1
  headMove a1 r1 -> a2 r2 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 40
  fwalk 7
  headMove a2 r2 -> a3 r3 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 40
  fwalk 5
  headMove a3 r3 -> a4 r4 atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 40
  fwalk 6
  headMove a4 r4 -> a5 r5 atIndex (f+160) withSize (f+192+pad) padding pad
  exact encodeKey r5 a5 hi af small outside stack (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
