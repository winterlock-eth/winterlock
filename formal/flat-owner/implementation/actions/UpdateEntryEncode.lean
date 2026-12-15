import FlatV.UpdateEntryKey

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ start : Nat} {tag : B256} {S : List B256}

private theorem keyCall (size : M.size = f+352+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+544 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (fields : Edit.Fits s 68) (stack : S.length ≤ 25) (gas : 5100 ≤ G) (spent : start ≤ G+4900) :
    Reaches prog s (St b (Nat.toB256 (f+544) :: Nat.toB256 (f+224) ::
      Nat.toB256 68 :: Nat.toB256 (f+96) :: Nat.toB256 (cdw s 36) :: tag :: S) M G)
      t_35c4_c155 (EncodedAt b S start f (f+544) δ) := by
  obtain ⟨_,⟨m,g,cost,sz,wm,fm,rfl⟩,call⟩ :=
    encodeKey (G:=G-27) (tag:=Nat.toB256 1964) (S:=Nat.toB256 (f+544) ::
      Nat.toB256 (f+224) :: Nat.toB256 68 :: Nat.toB256 (f+96) :: Nat.toB256 (cdw s 36) :: tag :: S)
      size wf fp low upper al small fields (by wroom) (by omega)
  refine ⟨_,⟨m,g-23,by omega,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-27+27 by omega]
  owalk 7
  rw [show Nat.toB256 (f+224) + Bytes.toB256 [128] = Nat.toB256 (f+352) from add_eq _ 128]
  refine rx_callRet rfl call ?_
  rw [show g = g-23+23 by omega]
  owalk 7
  rw [Nat.add_sub_cancel]
  exact rx_ret

theorem encode (size : M.size = f+192+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+544 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (fields : Edit.Fits s 68) (stack : S.length ≤ 25) (gas : 10000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (f+224) :: Nat.toB256 68 :: Nat.toB256 (f+96) ::
      Nat.toB256 (cdw s 36) :: tag :: S) M G) t_3572_c144 (EncodedAt b S G f (f+544) δ) := by
  fpay 20
  fwalk 5
  rowMove size -> sz1 atIndex (f+224) withSize (f+256+δ) padding δ
  fpay 45
  fwalk 9
  fby rx_mloadN (i':=f+96) (by onorm) sz1 (by omega) (by omega) rfl (by wroom)
  fwalk 1
  rowMove sz1 -> sz2 atIndex (f+256) withSize (f+288+δ) padding δ
  fpay 40
  fwalk 4
  fby rx_mloadN (i':=f+128) (by onorm) sz2 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove sz2 -> sz3 atIndex (f+288) withSize (f+320+δ) padding δ
  fpay 40
  fwalk 4
  fby rx_mloadN (i':=f+160) (by onorm) sz3 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove sz3 -> sz4 atIndex (f+320) withSize (f+352+δ) padding δ
  fpay 20
  fwalk 2
  fby rx_jump (fs:=prog) (j:=155) (g:=t_35c4_c155) rfl
  rw [show Nat.toB256 (f+224) + Bytes.toB256 [1,64] = Nat.toB256 (f+544) from add_eq _ 320]
  refine keyCall sz4 (by mem_disch) ?_ low upper al small fields stack (by omega) (by omega)
  unfold mword
  mem_simp
  exact fp

end Blanc.Lift.FlatSafeOwner.Live.Update
