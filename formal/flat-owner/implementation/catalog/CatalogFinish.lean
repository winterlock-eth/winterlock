import FlatV.ConfigArgs
import FlatV.LiveManager
import FlatV.LiveCommitManager

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f id G : Nat} {tag : B256} {S : List B256}

private theorem event (write : s.isStatic = false) (room : Room M f 0)
    (inside : f ≤ M.size) (high : f+32 ≤ 65536) (al : M.size%32=0)
    (stack : S.length ≤ 4) (gas : 5000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G)
      t_0681_c3 (CommitDone S G 5000) := by
  have wf := room.wf
  have low := room.low
  have hp : (Nat.toB256 f).toNat = f := by rw [toNat_toB256',Nat.mod_eq_of_lt (by omega)]
  have len : (Bytes.toB256 [32]+Nat.toB256 f-Nat.toB256 f).toNat = 32 := by
    change (Nat.toB256 32+Nat.toB256 f-Nat.toB256 f).toNat = 32
    rw [add_eq,sub_eq,toNat_toB256']
    omega
  have covers (x : B256) : f+32 ≤ (M.write f x.toBytes).size := by
    rw [Mem.size_write_of_size rfl al (B256.length_toBytes x)]
    exact (OwnerEvm.memExtSize_ge _ _ _).resolve_right (by decide)
  simp only [Config.args,List.cons_append,List.nil_append]
  fpay 80
  fwalk 5
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl al (by omega) room.free (by wroom)
  fwalk 5
  refine Reaches.write hp al (by omega) (by omega) (by omega) fun _ _ => ?_
  fpay 1500
  fwalk 3
  fby rx_jump (fs := prog) (j := 90) (g := t_06b5_c90) rfl
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl (write_aligned al _ _)
    (le_trans (by omega) (write_ge al _ _))
    (by rw [read_write_disj wf (.inl (by omega))]; exact room.free) (by wroom)
  fwalk 4
  fby rx_log2In (c := 1381) write hp len rfl (write_aligned al _ _) (covers _) rfl
  fwalk 7
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,_,by omega,rfl⟩

/-- After changing the profile, recheck a surviving manager, emit the
configuration event and restore the caller's stack. -/
theorem finish (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f 1152) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (high : f ≤ 41000) (aligned : M.size%32=0) (af : (f+28)%32=0)
    (mgr : CanManage s b (cdw s 292)) (stack : S.length ≤ 4) (gas : 85000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+85000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G)
        t_0678_c3 (.returned (St u S m g)) := by
  have low := room.low
  obtain ⟨c,m,h,cost,_,size,sp,_,call⟩ :=
    manager (n := 0) (G := G-18) (tag := Nat.toB256 1665)
      (S := Nat.toB256 id :: (Config.args s ++ tag :: S)) fork room (by omega)
      (by omega) (by omega) aligned (by omega) af (by decide) mgr
      (by simp only [Config.args,List.length_append,List.length_cons,List.length_nil]; omega) (by omega)
  obtain ⟨_,⟨u,N,g,paid,rfl⟩,done⟩ := event (id := id) (tag := tag) (S := S) (G := h)
    (b := c) write sp (by omega) (by omega) (by omega) stack (by omega)
  refine ⟨u,N,g,by omega,?_⟩
  rw [show G = G-18+18 by omega]
  simp only [Config.args,List.cons_append,List.nil_append]
  owalk 4
  exact rx_callRet rfl call done

end Blanc.Lift.FlatSafeOwner.Live.Catalog
