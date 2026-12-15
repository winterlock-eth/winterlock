import FlatV.RecoverEntryStore
import FlatV.RecoverEntryInit

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

theorem head (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+96+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+96)) (low : 128 ≤ f)
    (upper : f+1440 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1440) δ extra) (valid : role ≤ 1) (era : cdw s 36 < 2^64)
    (heir : cdw s 68 < 2^128) (stack : S.length ≤ 16) (gas : 70000+extra ≤ G)
    (spent : start ≤ G+10000) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 96 ::
      Nat.toB256 32 :: Nat.toB256 64 :: Nat.toB256 (4+role) :: Nat.toB256 1964 ::
      Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      (tailAt 28 t_0d1c_c13) (GrantOut b S start 80000 (f+1440) δ extra) := by
  have shift := fork.rules_shifts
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
  fwalk 6
  rowMove sz2 -> sz3 atIndex 0 withSize (f+96+δ) padding 0
  fpay 10
  fwalk 1
  rowMove sz3 -> sz4 atIndex 32 withSize (f+96+δ) padding 0
  fpay 80
  fwalk 3
  fby rx_keccakN (i':=0) (sz':=64) (c:=42) rfl rfl sz4 (by omega) (by omega) rfl rfl (by wroom)
  refine fill fork sz4 (by mem_disch) ?_ low upper al small (row_state ..) mgr valid era heir stack
    (by omega) (by omega)
  unfold mword
  mem_simp
  exact fp

end Blanc.Lift.FlatSafeOwner.Live.Recover
