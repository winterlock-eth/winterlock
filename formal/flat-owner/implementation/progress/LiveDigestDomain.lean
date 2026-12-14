import FlatV.LiveDigestRow

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start budget : Nat}
  {body tag : B256} {S : List B256}

private theorem digestDomain (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1696) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1696)
    (mgr : CanManage s before (cdw s 4)) (same : b.state = before.state)
    (stack : S.length ≤ 24) (gas : 35000 ≤ G) (spent : start+35000 ≤ G+budget) :
    Reaches prog s (St b (body :: Nat.toB256 (cdw s 4) :: Nat.toB256 3 :: tag :: S)
      M G) t_172f_c95 (DigestOut before S start budget) := by
  have push := fork.rules_push0
  fpay 9
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 350
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fwrite 1728 memsz 1696 fee 9
  fby rx_chainid (rules_chainid fork) (by wroom)
  fwalk 6
  fwrite 1760 memsz 1760 fee 7
  fwalk 4
  fwrite 1792 memsz 1792 fee 6
  fwalk 6
  fwrite 1824 memsz 1824 fee 6
  fwalk 5
  fby rx_mloadN (i' := 64) (v := Nat.toB256 1696) (n := 1856)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact fp) (by wroom)
  fwalk 6
  fwrite 1696 memsz 1856 fee 3
  fwalk 2
  fwrite 64 memsz 1856 fee 3
  fwalk 1
  fby rx_mloadN (i' := 1696) (v := Nat.toB256 128) (n := 1856)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by rw [read_write_disj (by mem_disch) (.inr (by rw [B256.length_toBytes]; decide))]
        exact (congrArg Bytes.toB256 (read_write_self (by mem_disch) (B256.length_toBytes _).symm)).trans
          (B256.toB256_toBytes _)) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := 1728) (sz' := 128) (n := 1856) (c := 54)
    rfl rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    rfl rfl (by wroom)
  fwalk 3
  fby rx_jump (fs := prog) (j := 139) (g := t_1796_c139) rfl
  refine digestRow fork ?_ (by mem_disch) ?_ mgr ((row_state ..).trans same) stack (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    rw [read_write_self (by mem_disch) (B256.length_toBytes _).symm]
    exact B256.toB256_toBytes _

theorem digestBody (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1696) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1600)
    (mgr : CanManage s before (cdw s 4)) (same : b.state = before.state)
    (stack : S.length ≤ 24) (gas : 36000 ≤ G) (spent : start+36000 ≤ G+budget) :
    Reaches prog s (St b (Nat.toB256 1696 :: Nat.toB256 (cdw s 4) :: Nat.toB256 3 :: tag :: S)
      M G) t_0810_c123 (DigestOut before S start budget) := by
  fpay 105
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 6
  fby rx_mstoreN (i' := 1600) (c := 3) (M' := M.write 1600 (Nat.toB256 64).toBytes)
    rfl size rfl rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (n := 1696) (c := 3)
    (M' := (M.write 1600 (Nat.toB256 64).toBytes).write 64 (Nat.toB256 1696).toBytes)
    rfl (by rw [Mem.size_write_word_at,size]; rfl) rfl rfl
  fwalk 1
  fby rx_mloadN (i' := 1600) (v := Nat.toB256 64) (n := 1696)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := 1632) (sz' := 64) (n := 1696) (c := 42)
    rfl rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    rfl rfl (by wroom)
  fwalk 1
  fby rx_jump (fs := prog) (j := 95) (g := t_172f_c95) rfl
  refine digestDomain fork ?_ (by mem_disch) ?_ mgr same stack (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword; mem_simp

end Blanc.Lift.FlatSafeOwner.Live
