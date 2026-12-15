import FlatV.UpdateEntryStore
import FlatV.RecoverEntryInit

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

theorem head {group : B256} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+96+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+96)) (low : 128 ≤ f)
    (upper : f+1536 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1536) δ extra) (valid : role ≤ 1) (fields : Edit.Fits s 68) (stack : S.length ≤ 16) (gas : 70000+extra ≤ G)
    (spent : start ≤ G+10000) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 96 ::
      Nat.toB256 32 :: Nat.toB256 64 :: group :: Nat.toB256 4999 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: Nat.toB256 (role+1) :: Nat.toB256 5018 ::
      Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      (tailAt 37 t_12fc_c19) (GrantOut b S start 80000 (f+1536) δ extra) := by
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 5
  rowMove size -> sz1 atIndex 0 withSize (f+96+δ) padding 0
  fpay 10
  fwalk 2
  rowMove sz1 -> sz2 atIndex 32 withSize (f+96+δ) padding 0
  fpay 80
  fwalk 2
  fby rx_keccakN (i':=0) (sz':=64) (c:=42) rfl rfl sz2 (by omega) (by omega) rfl rfl (by wroom)
  fwalk 4
  rowMove sz2 -> sz3 atIndex 0 withSize (f+96+δ) padding 0
  fpay 10
  fwalk 2
  rowMove sz3 -> sz4 atIndex 32 withSize (f+96+δ) padding 0
  fpay 80
  fwalk 2
  fby rx_keccakN (i':=0) (sz':=64) (c:=42) rfl rfl sz4 (by omega) (by omega) rfl rfl (by wroom)
  refine fill fork sz4 (by mem_disch) ?_ low upper al small (row_state ..) mgr valid fields stack
    (by omega) (by omega)
  unfold mword
  mem_simp
  exact fp

end Blanc.Lift.FlatSafeOwner.Live.Update
