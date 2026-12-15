import FlatV.RecoverEntryEncode
import FlatV.RecoverEntrySeal

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

theorem planCall (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+192+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+1440 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1440) δ extra) (same : u.state = b.state)
    (valid : role ≤ 1) (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (stack : S.length ≤ 16) (gas : 50000+extra ≤ G) (spent : start ≤ G+30000) :
    Reaches prog s (St u (Nat.toB256 12710 :: Nat.toB256 (f+224) :: Nat.toB256 36 ::
      Nat.toB256 (f+96) :: Nat.toB256 2064 :: Nat.toB256 (cdw s 4) :: Nat.toB256 (4+role) ::
      Nat.toB256 1922 :: Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 94 t_0810_c12)
      (GrantOut b S start 80000 (f+1440) δ extra) := by
  obtain ⟨_,⟨m,g,cost,sz,wm,fm,rfl⟩,call⟩ :=
    encode (b:=u) (G:=G-8) (tag:=Nat.toB256 2064)
      (S:=Nat.toB256 (cdw s 4) :: Nat.toB256 (4+role) :: Nat.toB256 1922 ::
        Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S)
      size wf fp low (by omega) al small era heir (by wroom) (by omega)
  rw [show G = G-8+8 by omega]
  fby rx_callRet rfl call
  refine sealGrant (f:=f+192) (n:=224) (δ:=δ) (k:=t_0782_c5) fork sz wm fm
    (by omega) upper (by omega) small (by decide) (by omega) mgr same (by wroom) (by omega) ?_
  intro v m word h e offset left state ms wn fn'
  refine ⟨_,⟨e,offset,v,m,word,h-23,by omega,state,ms,wn,fn',rfl⟩,?_⟩
  rw [show h = h-23+23 by omega]
  owalk 7
  rw [Nat.add_sub_cancel]
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Recover
