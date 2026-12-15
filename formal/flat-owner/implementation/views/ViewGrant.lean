import FlatV.ViewDigest
import FlatV.ViewDigestArgs
import FlatV.UpdateEntryDigest
import FlatV.RecoverEntryDigest

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

def editDigestSelector : Nat := 0xee11acdf
def resetDigestSelector : Nat := 0x8c5fe32a

theorem editDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 292 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (target : cdw s 36 < 2^128)
    (fields : Edit.Fits s 68) (role : cdw s 260 ≤ 1)
    (sel : cdw s 0 / 2^224 = editDigestSelector) (gas : 91100 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (Edit.editHash s (words s b) (cdw s 260))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 161) (cost := 132) (f := t_04c0_c161) image fresh fork value
    (by omega) hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  refine Reaches.pay 419 (by omega) fun g _ => ?_
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (editArgs fork (by decide) lo hi actor target role)
  fwalk 2
  obtain ⟨_,⟨e,offset,v,m,word,h,paid,_,sz,wm,fm,rfl⟩,run⟩ :=
    Update.runDigest (b:=b) (G:=g) (S:=[Nat.toB256 editDigestSelector]) (tag:=Nat.toB256 482) fork
      { startRoom with high := by decide } (by rw [startSize]) (by rw [startSize]; decide)
      (by decide) (by rw [startSize]) (δ:=0) (by decide) (by decide)
      (.view actor (by decide)) role fields (by decide) (by omega)
  obtain ⟨exactWord,_,_⟩ := Edit.edit_digest_bytes (n:=0) fork actor target role
    { startRoom with high := by decide } (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have := (List.cons.inj exactWord).1
  subst word
  fby rx_callRet rfl run
  exact returnDigest wm sz fm (by omega) (by omega) (by omega) (by decide) (by omega)

theorem resetDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 196 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (role : cdw s 164 ≤ 1) (sel : cdw s 0 / 2^224 = resetDigestSelector) (gas : 91100 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (Reset.resetHash s (words s b) (cdw s 164))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 167) (cost := 133) (f := t_042f_c167) image fresh fork value
    (by omega) hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  refine Reaches.pay 335 (by omega) fun g _ => ?_
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (resetArgs fork (by decide) lo hi actor role)
  fwalk 2
  have room : Room startMem 128 2048 := { startRoom with high := by decide }
  obtain ⟨_,⟨e,offset,v,m,word,h,paid,_,sz,wm,fm,rfl⟩,run⟩ :=
    Recover.runDigest (b:=b) (G:=g) (S:=[Nat.toB256 resetDigestSelector]) (tag:=Nat.toB256 482) fork
      room (by rw [startSize]) (by rw [startSize]; decide)
      (by decide) (by rw [startSize]) (δ:=0) (by decide) (by decide)
      (.view actor (by decide)) role era heir (by decide) (by omega)
  obtain ⟨exactWord,_,_,_⟩ := Reset.digest (u:=0) fork room actor role
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have := (List.cons.inj exactWord).1
  subst word
  fby rx_callRet rfl run
  exact returnDigest wm sz fm (by omega) (by omega) (by omega) (by decide) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
