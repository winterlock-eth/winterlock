import FlatV.LiveFront
import FlatV.UpdateEnd
import FlatV.UpdateEncoding
import FlatV.LiveCommitEvent

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag blank issuer : B256}
    {S : List B256}

theorem clearEvent (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f managerSpace) (size : M.size=f+28)
    (hi : f ≤ 45000) (af : (f+28)%32=0) (fields : Edit.Fits s 68)
    (mgr : CanManage s b (cdw s 324)) (stack : S.length≤2) (gas : 90000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 64 :: 0 :: Nat.toB256 (cdw s 36) :: blank :: 0 ::
        issuer :: (args s ++ tag :: S)) M G) (tailAt 52 t_0e19_c14) (CommitDone S G 90000) := by
  have low := room.low
  have length : (Nat.toB256 (f+192)-Nat.toB256 f).toNat = 192 := by
    rw [sub_eq,toNat_toB256']
    omega
  let topic := Nat.toB256 0x5f8773c792bf5a134cb253293bd454bb4757afea3728aa474a9648be0ebe0f11
  let st := topic :: Nat.toB256 (cdw s 36) :: 0 :: blank :: 0 :: issuer :: (args s ++ tag :: S)
  have short : st.length ≤ 18 := by
    simp only [st,args,List.length_cons,List.length_append,List.length_nil]; omega
  obtain ⟨m,g,cost,sz,rm,_,call⟩ :=
    encodeCandidate (G:=G-41) (b:=b) (tag:=Nat.toB256 3795) (S:=st) (j:=0) (n:=960)
      room (by omega) (by omega) (by omega) (by omega) af (by decide) fields (by omega) (by omega)
  simp only [st,args,List.cons_append,List.nil_append] at call ⊢
  rw [show G = G-41+41 by omega]
  fby rx_mloadN (i':=64) rfl size af (by omega) room.free (by wroom)
  fwalk 10
  fby rx_callRet rfl call
  rw [show g = g-3068+3068 by omega]
  fwalk 2
  fby rx_mloadN (i':=64) rfl sz (by omega) (by omega) rm.free (by wroom)
  fwalk 4
  fby rx_log3In (i':=f) (sz':=192) (c:=3036) write (by onorm) length sz (by omega) (by omega) rfl
  fwalk 2
  fby rx_jump (fs:=prog) (j:=16) (g:=t_0fa5_c16) rfl
  let v := b.addLog ⟨s.currentTarget,[topic,Nat.toB256 (cdw s 36),0],(m.read f 192).1⟩
  have check := mgr.same (u:=v) rfl
  obtain ⟨c,N,h,paid,run⟩ :=
    finish (G:=g-3068) (tag:=tag) (S:=S) (x:=0) (y:=issuer) fork rm (by omega)
      (by omega) (by omega) (by omega) af (by decide) check stack (by omega)
  exact ⟨_,⟨c,N,h,by omega,rfl⟩,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
