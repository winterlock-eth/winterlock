import FlatV.RecoverEntryPlan
import FlatV.RecoverEntryInit

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

theorem fill {u : Devm} {slot mask : B256} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+96+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+96)) (low : 128 ≤ f)
    (upper : f+1440 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (same : u.state = b.state) (mgr : Signer s b (cdw s 4) (f+1440) δ extra) (valid : role ≤ 1) (era : cdw s 36 < 2^64)
    (heir : cdw s 68 < 2^128) (stack : S.length ≤ 16) (gas : 60000+extra ≤ G)
    (spent : start ≤ G+20000) :
    Reaches prog s (St u (slot :: mask :: Nat.toB256 96 :: Nat.toB256 32 :: Nat.toB256 64 :: Nat.toB256 (4+role) :: Nat.toB256 1922 ::
      Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      (tailAt 54 t_0c6c_c12) (GrantOut b S start 80000 (f+1440) δ extra) := by
  fpay 80
  fwalk 1
  fby rx_mloadN (i':=64) (v:=Nat.toB256 (f+96)) rfl size (by omega) (by omega)
    fp (by wroom)
  fwalk 4
  rw [show Nat.toB256 (f+96) + Nat.toB256 96 = Nat.toB256 (f+192) from add_eq _ 96]
  rowMove size -> sz5 atIndex 64 withSize (f+96+δ) padding 0
  fpay 3
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 10
  fwalk 1
  rowMove sz5 -> sz6 atIndex (f+96) withSize (f+128+δ) padding δ
  fpay 6
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 6
  rowMove sz6 -> sz7 atIndex (f+128) withSize (f+160+δ) padding δ
  fpay 40
  fwalk 7
  rowMove sz7 -> sz8 atIndex (f+160) withSize (f+192+δ) padding δ
  fpay 50
  fwalk 1
  fby rx_mloadN (i':=64) (v:=Nat.toB256 (f+192)) rfl sz8 (by omega) (by omega)
    (by mem_simp) (by wroom)
  fwalk 10
  rw [show Nat.toB256 32 + Nat.toB256 (f+192) = Nat.toB256 (f+224) by
    rw [add_eq,Nat.add_comm 32]]
  refine planCall fork sz8 (by mem_disch) ?_ low upper al small mgr
    ((row_state ..).trans ((row_state ..).trans same)) valid era heir stack (by omega) (by omega)
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live.Recover
