import FlatV.UpdateClearEvent
import FlatV.UpdateClearSlots
import FlatV.UpdateDeleteGuard
import FlatV.UpdateCopy

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag blank issuer : B256}
    {S : List B256}

theorem clear (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f (192+(576+managerSpace))) (size : M.size=f+28)
    (hi : f ≤ 41000) (af : (f+28)%32=0)
    (lower : 260 ≤ s.data.length) (limit : s.data.length < 2^64)
    (ht : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (count : Edit.countAt (cdw s 36) (words s b) < 2^64)
    (mgr : CanManage s b (cdw s 324)) (safe : SafeOther s b (cdw s 36) (cdw s 324))
    (stack : S.length≤2) (gas : 370000 ≤ G) :
    Reaches prog s (St b (blank :: 0 :: issuer :: (args s ++ tag :: S)) M G)
      t_0eb1_c15 (CommitDone S G 370000) := by
  let st := blank :: 0 :: issuer :: (args s ++ tag :: S)
  have short : st.length ≤ 15 := by
    simp only [st,args,List.length_cons,List.length_append,List.length_nil]; omega
  have low := room.low
  obtain ⟨m,g,cost,sz,rm,_,key,read⟩ :=
    copy (G:=G-41) (tag:=Nat.toB256 3780) (b:=b)
      (S:=Nat.toB256 (cdw s 36) :: Nat.toB256 3785 :: st)
      fork room (by omega) (by omega) (by omega) (by omega) af (by decide)
      lower limit fields (by wroom) (by omega)
  obtain ⟨c,t,h,paid,ts,rt,_,code,head,_,moved⟩ :=
    advance (G:=g-12) (tag:=Nat.toB256 3785) (b:=b) (S:=st) (pad:=28)
      fork write rm (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
      ht low le_rfl key.generic fields.generic count (by omega) (by omega)
  simp only [st,args,List.cons_append,List.nil_append] at moved read ⊢
  rw [show G = G-41+41 by omega]
  fwalk 4
  fby rx_calldatasize (by wroom)
  fwalk 7
  rw [endArg limit]
  fby rx_callRet rfl read
  rw [show g = g-12+12 by omega]
  fwalk 2
  fby rx_callRet rfl moved
  refine clearSlots (S:=S) (tag:=tag) (blank:=blank) (issuer:=issuer)
    fork write rt (by omega) (by omega) ht stack (by omega) ?_
  intro u N j keep same space ns spent
  have post := otherManagerCleared head keep (fun a => (same a).trans (code a)) mgr safe
  obtain ⟨_,⟨d,V,k,endCost,rfl⟩,done⟩ :=
    clearEvent (G:=j) (blank:=blank) (issuer:=issuer) (tag:=tag) (S:=S)
      fork write space (by omega) (by omega) (by omega) fields post stack (by omega)
  exact ⟨_,⟨d,V,k,by omega,rfl⟩,done⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
