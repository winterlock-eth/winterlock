import FlatV.RecoverEntry
import FlatV.LiveDigestDomain
import FlatV.ResetDigest

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ start : Nat} {tag : B256} {S : List B256}

def EncodedAt (b : Devm) (S : List B256) (start f last δ : Nat) (o : Outcome) : Prop :=
  ∃ (m : Mem) (g : Nat), start ≤ g+10000 ∧ m.size = last+δ ∧ Mem.Wf m ∧
    mword m 64 = Nat.toB256 (f+192) ∧ o = .returned (St b (Nat.toB256 last :: S) m g)

namespace Recover

private theorem plan (size : M.size = f+320+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+448 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (stack : S.length ≤ 26) (gas : 5000 ≤ G) (spent : start ≤ G+5000) :
    Reaches prog s (St b (Nat.toB256 (f+448) :: Nat.toB256 (f+224) ::
      Nat.toB256 36 :: Nat.toB256 (f+96) :: tag :: S) M G)
      t_31df_c138 (EncodedAt b S start f (f+448) δ) := by
  fpay 120
  fwalk 5
  fby rx_callRet rfl (arg64 (by wroom) (by decide) era)
  fwalk 5
  rowMove size -> sz1 atIndex (f+320) withSize (f+352+δ) padding δ
  fpay 120
  fwalk 6
  fby rx_callRet rfl (arg128 (by wroom) (by decide) heir)
  fwalk 5
  rowMove sz1 -> sz2 atIndex (f+352) withSize (f+384+δ) padding δ
  fpay 30
  fwalk 7
  rowMove sz2 -> sz3 atIndex (f+384) withSize (f+416+δ) padding δ
  fpay 40
  fwalk 9
  rowMove sz3 -> sz4 atIndex (f+416) withSize (f+448+δ) padding δ
  fpay 16
  fwalk 3
  refine ⟨_,⟨_,_,?_,sz4,by mem_disch,?_,rfl⟩,rx_ret⟩
  · omega
  · unfold mword
    mem_simp
    exact fp

theorem encode (size : M.size = f+192+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192)) (low : 128 ≤ f)
    (upper : f+448 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (stack : S.length ≤ 26) (gas : 10000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (f+224) :: Nat.toB256 36 :: Nat.toB256 (f+96) ::
      tag :: S) M G) t_31a6_c94 (EncodedAt b S G f (f+448) δ) := by
  fpay 40
  fwalk 8
  fby rx_mloadN (i':=f+96) (by onorm) size (by omega) (by omega) rfl (by wroom)
  fwalk 1
  rowMove size -> sz1 atIndex (f+224) withSize (f+256+δ) padding δ
  fpay 40
  fwalk 4
  fby rx_mloadN (i':=f+128) (by onorm) sz1 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove sz1 -> sz2 atIndex (f+256) withSize (f+288+δ) padding δ
  fpay 40
  fwalk 4
  fby rx_mloadN (i':=f+160) (by onorm) sz2 (by omega) (by omega) rfl (by wroom)
  fwalk 4
  rowMove sz2 -> sz3 atIndex (f+288) withSize (f+320+δ) padding δ
  fpay 20
  fwalk 2
  fby rx_jump (fs:=prog) (j:=138) (g:=t_31df_c138) rfl
  rw [show Nat.toB256 (f+224) + Bytes.toB256 [224] = Nat.toB256 (f+448) from add_eq _ 224]
  refine plan sz3 (by mem_disch) ?_ low upper al small era heir stack (by omega) (by omega)
  unfold mword
  mem_simp
  exact fp

end Recover
end Blanc.Lift.FlatSafeOwner.Live
