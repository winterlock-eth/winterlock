import FlatV.UpdateEntryEncode
import FlatV.RecoverEntrySeal

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

theorem keyBody (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+192+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+1536 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1536) δ extra) (same : u.state = b.state)
    (valid : role ≤ 1) (fields : Edit.Fits s 68)
    (stack : S.length ≤ 16) (gas : 50000+extra ≤ G) (spent : start ≤ G+30000) :
    Reaches prog s (St u (Nat.toB256 (f+96) :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: Nat.toB256 (role+1) :: Nat.toB256 4797 ::
      Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_12aa_c102
      (GrantOut b S start 80000 (f+1536) δ extra) := by
  obtain ⟨_,⟨m,g,cost,sz,wm,fm,rfl⟩,call⟩ :=
    encode (b:=u) (G:=G-42) (tag:=Nat.toB256 2064)
      (S:=Nat.toB256 (cdw s 4) :: Nat.toB256 (role+1) :: Nat.toB256 4797 ::
        Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S)
      size wf fp low (by omega) al small fields (by wroom) (by omega)
  rw [show G = G-42+42 by omega]
  fwalk 3
  fby rx_mloadN (i':=64) rfl size (by omega) (by omega) fp (by wroom)
  fwalk 8
  rw [show Bytes.toB256 [32] + Nat.toB256 (f+192) = Nat.toB256 (f+224) by
    change Nat.toB256 32 + _ = _
    rw [add_eq,Nat.add_comm 32]]
  fby rx_callRet rfl call
  refine sealGrant (f:=f+192) (n:=320) (δ:=δ) (k:=t_12bd_c102) fork sz wm fm
    (by omega) upper (by omega) small (by decide) (by omega) mgr same (by wroom) (by omega) ?_
  intro v m word h e offset left state ms wn fn'
  refine ⟨_,⟨e,offset,v,m,word,h-25,by omega,state,ms,wn,fn',rfl⟩,?_⟩
  rw [show h = h-25+25 by omega]
  owalk 8
  rw [Nat.add_sub_cancel]
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Update
