import FlatV.ResetBegin
import FlatV.LiveCommitManager
import FlatV.LiveRowWrite

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {s : Sevm} {b c : Devm} {M : Mem} {f p G : Nat} {tag x y z oldRoot : B256}
    {S : List B256} {P : Outcome → Prop}

theorem finishLogs {mask : B256} (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f 50000) (size : M.size=f+24) (af : (f+24)%32=0)
    (high : f ≤ 77000) (outside : p+128 ≤ f) (plan : Reset.PlanAt s M p)
    (stack : S.length ≤ 12) (gas : 16000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, m.size=f+32+24 → Room m f 50000 →
      Reset.PlanAt s m p → words s u = words s c →
      (∀ a, u.getCode a=c.getCode a) → G ≤ g+16000 →
      Reaches prog s (St u (Nat.toB256 p :: Nat.toB256 6879 :: Nat.toB256 (cdw s 68) ::
        Nat.toB256 5523 :: x :: y :: z :: oldRoot :: Nat.toB256 p :: tag :: S) m g)
        (tailAt 148 t_1911_c137) P) :
    Reaches prog s (St c (Nat.toB256 1 :: mask :: Nat.toB256 0 ::
      Nat.toB256 f :: x :: y :: z :: oldRoot :: Nat.toB256 p :: tag :: S) M G)
      (tailAt 109 t_1911_c137) P := by
  have low := room.low
  have hi := room.high
  have lo := plan.lo
  have aligned : M.size%32=0 := by omega
  have mem := room
  have sz : M.size = M.size := rfl
  have keep : Keeps M M f := fun _ _ _ => rfl
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 3
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 1600
  fwalk 7
  fby rx_log3In (i' := f) (sz' := 0) (c := 1500) write (by onorm) rfl sz aligned (by omega) rfl
  fwalk 4
  fby rx_mloadN (i':=p+64) (by onorm) sz aligned (by omega)
    ((keep _ (by omega) (by omega)).trans plan.profile) (by wroom)
  fwalk 1
  fby rx_mloadN (i':=64) rfl sz aligned (by omega) mem.free (by wroom)
  fwalk 2
  rowMove sz -> last atIndex f withSize (f+32+24) padding 24
  have wf := mem.wf
  have len : (Bytes.toB256 [32]+Nat.toB256 f-Nat.toB256 f).toNat = 32 := by
    change (Nat.toB256 32+Nat.toB256 f-Nat.toB256 f).toNat = 32
    rw [add_eq,sub_eq,toNat_toB256']
    omega
  fpay 1500
  fwalk 5
  fby rx_mloadN (v:=Nat.toB256 f) (i':=64) rfl last (by omega) (by omega)
    (by rw [read_write_disj wf (.inl (by omega))]; exact mem.free) (by wroom)
  fwalk 4
  fby rx_log2In (i':=f) (c:=1381) write (by onorm) len last (by omega) (by omega) rfl
  fwalk 4
  fby rx_mloadN (i':=p+32) (v:=Nat.toB256 (cdw s 68)) (by onorm;omega)
    last (by omega) (by omega)
    (by rw [read_write_disj wf (.inl (by omega))]; exact (keep _ (by omega) (by omega)).trans plan.row)
    (by wroom)
  fwalk 2
  refine tail _ _ _ last ⟨by mem_disch,?_,low,hi⟩ (plan.kept outside (keep.thenKeep ?_ le_rfl))
    ?_ ?_ (by omega)
  · rw [read_write_disj wf (.inl (by omega))]
    exact mem.free
  · intro j l h
    unfold mword
    rw [read_write_disj wf (.inl h)]
  · funext j
    simp only [words,sto_addLog,sto_afterSload]
  · intro a
    exact (code_load _ _ _ _).trans (code_load _ _ _ _)

end Blanc.Lift.FlatSafeOwner.Live.Recover
