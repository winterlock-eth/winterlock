import FlatV.RecoverCopyMemory
import FlatV.EditCopy

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad limit G off : Nat} {tag : B256}
    {S : List B256}

theorem arg8 (room : S.length ≤ 32) (lo : off < 2^256) (width : cdw s off < 2^8) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: tag :: S) M (G+52)) t_2a9f_c133
      (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt lo]
  owalk 2
  refine rx_and (v := Nat.toB256 (cdw s off)) ?_ (by wroom) ?_
  · change Nat.toB256 (cdw s off) &&& Nat.toB256 (2^8-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : cdw s off < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^8-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt width]
  owalk 3
  refine rx_branchTo_succ (g := t_0a2d_c8) (by simp [B256.eqCheck]; decide) rfl ?_
  owalk 4
  exact rx_ret

theorem copyRest (size : M.size = f+64+pad)
    (hi : f≤80000) (af : (f+pad)%32=0) (small : pad<32)
    (bound : off+192 < 2^256) (fits : Fits s off) (stack : S.length ≤ 24)
    (gas : 2500 ≤ G) (spent : limit ≤ G+3500) :
    Reaches prog s (St b (Nat.toB256 (keyWord s off 64) :: Nat.toB256 f :: Nat.toB256 0 ::
      Nat.toB256 off :: Nat.toB256 s.data.length :: tag :: S) M G) t_3360_c96
      (fun o => ∃ (d : Devm), o = .returned d ∧ limit ≤ d.gasLeft+6000 ∧ d.memory.size = f+192+pad) := by
  obtain ⟨_,first,depth,mask⟩ := fits
  unfold keyWord at first depth mask
  rw [Nat.mod_eq_of_lt (by omega : off+96 < 2^256)] at first
  rw [Nat.mod_eq_of_lt (by omega : off+128 < 2^256)] at depth
  rw [Nat.mod_eq_of_lt (by omega : off+160 < 2^256)] at mask
  fpay 25
  fwalk 4
  rowMove size -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 120
  fwalk 5
  rw [show Nat.toB256 off + Bytes.toB256 [96] = Nat.toB256 (off+96) by onorm]
  fby rx_callRet rfl (Live.arg64 (off := off+96) (by wroom) (by omega) first)
  fwalk 4
  rowMove a3 -> a4 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 120
  fwalk 5
  rw [show Nat.toB256 off + Bytes.toB256 [128] = Nat.toB256 (off+128) by onorm]
  fby rx_callRet rfl (arg8 (off := off+128) (by wroom) (by omega) depth)
  fwalk 4
  rowMove a4 -> a5 atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 120
  fwalk 5
  rw [show Nat.toB256 off + Bytes.toB256 [160] = Nat.toB256 (off+160) by onorm]
  fby rx_callRet rfl (arg8 (off := off+160) (by wroom) (by omega) mask)
  fwalk 4
  rowMove a5 -> a6 atIndex (f+160) withSize (f+192+pad) padding pad
  fpay 25
  fby row_swap4
  fby row_swap3
  fby rx_pop
  fby rx_pop
  fby rx_pop
  refine ⟨_,⟨St _ _ _ _,rfl,?_,a6⟩,rx_ret⟩
  rw [St.gasLeft]
  omega

end Blanc.Lift.FlatSafeOwner.Live.Update
