import FlatV.LiveRowWrite
import FlatV.EditDefs

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f ptr G pad : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem packKey {base n : Nat} (room : Room M base n) (pos : base ≤ f)
    (near : f ≤ M.size+32) (upper : M.size ≤ f+128+pad) (alM : M.size%32=0) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ base) (inside : ptr+192 ≤ M.size)
    (stack : S.length ≤ 48) (gas : 5000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size = f+192+pad ∧ Room m base n ∧
      SFunc.RunExact prog s (St b (Nat.toB256 f :: Nat.toB256 ptr :: tag :: S) M G)
        t_33a2_c124 (.returned (St b (Nat.toB256 (f+192) :: S) m g)) := by
  suffices run : Reaches prog s (St b (Nat.toB256 f :: Nat.toB256 ptr :: tag :: S) M G)
      t_33a2_c124 (fun o => ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size = f+192+pad ∧
        Room m base n ∧ o = .returned (St b (Nat.toB256 (f+192) :: S) m g)) by
    obtain ⟨_,⟨m,g,cost,sz,rm,rfl⟩,r⟩ := run
    exact ⟨m,g,cost,sz,rm,r⟩
  have size := @Eq.refl _ M.size
  have wf := room.wf
  have low := room.low
  fpay 80
  fwalk 8
  fby rx_mloadN (i' := ptr) (by onorm) size (by omega) (by omega) rfl (by wroom)
  fwalk 1
  rowMove size -> a atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 80
  fwalk 3
  fby rx_mloadN (i' := ptr+32) (by onorm) a (by omega) (by omega) rfl (by wroom)
  fwalk 3
  rowMove a -> c atIndex (f+32) withSize (max M.size (f+64+pad)) padding pad
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := ptr+64) (by onorm) c (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove c -> d atIndex (f+64) withSize (max M.size (f+96+pad)) padding pad
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := ptr+96) (by onorm) d (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove d -> e atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := ptr+128) (by onorm) e (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove e -> h atIndex (f+128) withSize (f+160+pad) padding pad
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := ptr+160) (by onorm) h (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove h -> last atIndex (f+160) withSize (f+192+pad) padding pad
  fpay 60
  fwalk 2
  fby rx_jump (fs := prog) (j := 7) (g := t_0855_c7) rfl
  fwalk 5
  rw [show Nat.toB256 f + Bytes.toB256 [192] = Nat.toB256 (f+192) from add_eq f 192]
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,by omega,last,⟨by mem_disch,?_,low,room.high⟩,rfl⟩
  mem_simp
  exact room.free

theorem eventKey (room : Room M f managerSpace)
    (size : M.size = f+128+pad) (al : (f+pad)%32=0) (small : pad < 32)
    (high : f ≤ 81000) (before : ptr+192 ≤ f)
    (stack : S.length ≤ 48) (gas : 5000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size = f+192+pad ∧ Room m f managerSpace ∧
      SFunc.RunExact prog s (St b (Nat.toB256 f :: Nat.toB256 ptr :: tag :: S) M G)
        t_33a2_c124 (.returned (St b (Nat.toB256 (f+192) :: S) m g)) := by
  exact packKey (pad:=pad) room le_rfl (by omega) (by omega) (by omega) al small high
    before (by omega) stack gas

end Blanc.Lift.FlatSafeOwner.Live.Update
