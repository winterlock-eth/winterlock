import FlatV.UpdateOpeningBlank
import FlatV.ViewQuery

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag : B256} {r : RowData}

/-- During encoding each read stays inside the existing row and each store
extends the buffer by one word. The inverse theorem supplies the contents. -/
theorem encodeExact (fork : CoveredFork s.benvStat.fork)
    (high : f ≤ 768) (size : M.size = f+320) (aligned : f%32 = 0) (frame : RowFrame M f 288 r)
    (bounds : Widths r) (gas : 4000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g : Nat), G ≤ g+4000 ∧ m.size = f+608 ∧
      mword m 64 = Nat.toB256 (f+320) ∧
      SFunc.RunExact prog s (St b [Nat.toB256 (f+320), Nat.toB256 f, tag, Nat.toB256 rowSelector] M G)
        t_2d34_c76 (.returned (St c [Nat.toB256 (f+608), Nat.toB256 rowSelector] m g)) := by
  suffices Reaches prog s (St b [Nat.toB256 (f+320), Nat.toB256 f, tag, Nat.toB256 rowSelector] M G)
      t_2d34_c76 (fun o => ∃ (c : Devm) (m : Mem) (g : Nat) (x : B256),
        G ≤ g+4000 ∧ m.size = f+608 ∧ o = .returned (St c [x,Nat.toB256 rowSelector] m g)) by
    obtain ⟨_,⟨c,m,g,x,left,sz,rfl⟩,run⟩ := this
    obtain ⟨stack,fp,_⟩ := encode frame bounds (_root_.Blanc.Lift.Init.Member.erase_exact run)
    change [x,Nat.toB256 rowSelector] = _ at stack
    obtain rfl := (List.cons.inj stack).1
    exact ⟨_,_,_,left,sz,fp,run⟩
  have push := fork.rules_push0
  fpay 80
  fwalk 10
  fby rx_mloadN (i' := f) (by onorm) size (by omega) (by omega) frame.ptr (by wroom)
  fwalk 1
  fby rx_mloadN (i' := f+128) (by onorm) size (by omega) (by omega) rfl (by wroom)
  fwalk 1
  moveSized size -> a1 atIndex (f+320) withSize (f+352)
  clear size
  fpay 80
  fwalk 3
  fby rx_mloadN (i' := f+160) (by onorm) a1 (by omega) (by omega) rfl (by wroom)
  fwalk 3
  moveSized a1 -> a2 atIndex (f+352) withSize (f+384)
  clear a1
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := f+192) (by onorm) a2 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  moveSized a2 -> a3 atIndex (f+384) withSize (f+416)
  clear a2
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := f+224) (by onorm) a3 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  moveSized a3 -> a4 atIndex (f+416) withSize (f+448)
  clear a3
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := f+256) (by onorm) a4 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  moveSized a4 -> a5 atIndex (f+448) withSize (f+480)
  clear a4
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := f+288) (by onorm) a5 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  moveSized a5 -> a6 atIndex (f+480) withSize (f+512)
  clear a5
  fpay 80
  fwalk 2
  fby rx_jump (j := 128) (g := t_2da2_c128) rfl
  fwalk 4
  fby rx_mloadN (i' := f+32) (by onorm) a6 (by omega) (by omega) rfl (by wroom)
  fwalk 3
  moveSized a6 -> a7 atIndex (f+512) withSize (f+544)
  clear a6
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := f+64) (by onorm) a7 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  moveSized a7 -> a8 atIndex (f+544) withSize (f+576)
  clear a7
  fpay 80
  fwalk 4
  fby rx_mloadN (i' := f+96) (by onorm) a8 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  moveSized a8 -> a9 atIndex (f+576) withSize (f+608)
  clear a8
  fpay 40
  fwalk 4
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,_,_,by omega,a9,rfl⟩

end Blanc.Lift.FlatSafeOwner.Views
