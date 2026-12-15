import FlatV.LiveRowWrite
import FlatV.EditEnc
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b : Devm} {M : Mem} {f hp G pad n : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem encodeContext {domain target digest epoch count : Nat}
    (room : Room M f (192+n)) (size : M.size = f+pad) (al : M.size%32=0)
    (small : pad < 32) (high : f ≤ 80000) (ht : target < 2^128) (before : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (stack : S.length ≤ 40) (gas : 5000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size=f+192+pad ∧ Room m f (192+n) ∧ Keeps M m f ∧
      kec (m.read (f+32) 160).1 = contextHash domain target digest epoch count ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 hp :: Nat.toB256 target ::
        Nat.toB256 domain :: tag :: S) M G) t_36c4_c152 (.returned (St b (Nat.toB256 (192+f) :: S) m g)) := by
  suffices run : Reaches prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 hp :: Nat.toB256 target ::
        Nat.toB256 domain :: tag :: S) M G) t_36c4_c152 (fun o => ∃ (m : Mem) (g : Nat),
          G ≤ g+5000 ∧ m.size=f+192+pad ∧ o = .returned (St b (Nat.toB256 (192+f) :: S) m g)) by
    obtain ⟨_,⟨m,g,cost,sz,rfl⟩,r⟩ := run
    obtain ⟨_,_,eq,rm,kept,hash⟩ :=
      linkEncoding room ht before head he hc (_root_.Blanc.Lift.Init.Member.erase_exact r)
    have mem := congrArg Devm.memory eq
    rw [St.memory,St.memory] at mem
    rw [← mem] at rm kept hash
    exact ⟨m,g,cost,sz,rm,kept,hash,r⟩
  have low := room.low
  fpay 80
  fwalk 3
  rowMove size -> a atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 6
  rowMove a -> c atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 80
  fwalk 9
  fby rx_mloadN (i' := hp) (by onorm) c (by omega) (by omega) rfl (by wroom)
  fwalk 1
  rowMove c -> d atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := hp+32) (by onorm) d (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove d -> e atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := hp+64) (by onorm) e (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove e -> h atIndex (f+160) withSize (f+192+pad) padding pad
  fpay 60
  fwalk 2
  fby rx_jump (fs := prog) (j := 5) (g := t_0782_c5) rfl
  fwalk 7
  rw [show Nat.toB256 (32+f) + Bytes.toB256 [160] = Nat.toB256 (192+f) by
    change Nat.toB256 (32+f) + Nat.toB256 160 = _
    rw [add_eq]; congr 1; omega]
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,by omega,h,rfl⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
