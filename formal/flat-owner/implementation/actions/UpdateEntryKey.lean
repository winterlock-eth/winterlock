import FlatV.CatalogBeginArg
import FlatV.VoteSplitWords
import FlatV.EditDigest
import FlatV.RecoverEntryEncode

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ : Nat} {tag : B256} {S : List B256}

private theorem firstNonce (stack : S.length ≤ 36) (width : cdw s 164 < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 164 :: tag :: S) M (G+52)) t_2ddb_c117
      (.returned (St b (Nat.toB256 (cdw s 164) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 164 < 2^256)]
  owalk 2
  refine rx_and (v := Nat.toB256 (cdw s 164)) ?_ (by wroom) ?_
  · change Nat.toB256 (cdw s 164) &&& Nat.toB256 (2^64-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : cdw s 164 < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^64-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt width]
  owalk 3
  refine rx_branchTo_succ (g := t_0a57_c9) (by simp [B256.eqCheck]; decide) rfl ?_
  owalk 4
  exact rx_ret

/-- The checked six-word credential is copied into the statement body. -/
theorem encodeAt {j : Nat} (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 f) (low : 128 ≤ f)
    (outside : f ≤ j) (upper : j+192 ≤ 65536) (near : j ≤ M.size+32)
    (hi : M.size ≤ j+63) (aligned : M.size%32=0) (al : (j+δ)%32=0) (small : δ<32)
    (fields : Edit.Fits s 68) (stack : S.length ≤ 31) (gas : 5000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 68 :: Nat.toB256 j :: tag :: S) M G)
      t_340b_c141 (fun o => ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size = j+192+δ ∧
        Mem.Wf m ∧ mword m 64 = Nat.toB256 f ∧ o = .returned (St b S m g)) := by
  have size : M.size = M.size := rfl
  fpay 20
  fwalk 4
  rowMove size -> sz1 atIndex (j) withSize (j+32+δ) padding δ
  fpay 30
  fwalk 8
  rowMove sz1 -> sz2 atIndex (j+32) withSize (j+64+δ) padding δ
  fpay 120
  fwalk 7
  rw [show Sevm.dataWord s (Nat.toB256 68 + Bytes.toB256 [64]) = Nat.toB256 (cdw s 132) by
    change Sevm.dataWord s (Nat.toB256 132) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 132 < 2^256)]]
  fby rx_callRet rfl (Catalog.arg160 (x:=cdw s 132) fields.account (by wroom))
  fwalk 6
  rowMove sz2 -> sz3 atIndex (j+64) withSize (j+96+δ) padding δ
  fpay 120
  fwalk 6
  fby rx_callRet rfl (firstNonce (by wroom) fields.first)
  fwalk 5
  rowMove sz3 -> sz4 atIndex (j+96) withSize (j+128+δ) padding δ
  fpay 120
  fwalk 6
  fby rx_callRet rfl (Vote.byte (off:=196) (by wroom) (by decide) fields.depth)
  fwalk 5
  rowMove sz4 -> sz5 atIndex (j+128) withSize (j+160+δ) padding δ
  fpay 120
  fwalk 6
  fby rx_callRet rfl (Vote.byte (off:=228) (by wroom) (by decide) fields.mask)
  fwalk 5
  rowMove sz5 -> sz6 atIndex (j+160) withSize (j+192+δ) padding δ
  fpay 12
  fwalk 2
  refine ⟨_,⟨_,_,?_,sz6,by mem_disch,?_,rfl⟩,rx_ret⟩
  · omega
  · unfold mword
    mem_simp
    exact fp

theorem encodeKey (size : M.size = f+352+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+544 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (fields : Edit.Fits s 68) (stack : S.length ≤ 31) (gas : 5000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 68 :: Nat.toB256 (f+352) :: tag :: S) M G)
      t_340b_c141 (fun o => ∃ (m : Mem) (g : Nat), G ≤ g+5000 ∧ m.size = f+544+δ ∧
        Mem.Wf m ∧ mword m 64 = Nat.toB256 (f+192) ∧ o = .returned (St b S m g)) := by
  exact encodeAt (f:=f+192) (j:=f+352) (δ:=δ) wf fp (by omega) (by omega) upper
    (by omega) (by omega) (by omega) (by omega) small fields stack gas

end Blanc.Lift.FlatSafeOwner.Live.Update
