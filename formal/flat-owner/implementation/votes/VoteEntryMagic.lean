import FlatV.VoteEntryAbi
import FlatV.LiveMemory
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Edit Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G j : Nat} {tag : B256} {S : List B256}

private theorem writeMagic {v : B256} (room : Room M j 32)
    (low : j ≤ M.size) (high : M.size ≤ 50000) (aligned : M.size % 32 = 0)
    (stack : S.length ≤ 4) (gas : 400 ≤ G) :
    Halts prog s (St b (Nat.toB256 j :: v :: Nat.toB256 j :: S) M G) (tailAt 8 t_0203_c177) := by
  have hc := write_cost (j := j) aligned (by omega) (by omega)
  have st : (Nat.toB256 j).toNat = j := by rw [toNat_toB256',Nat.mod_eq_of_lt (by omega)]
  have hi := room.high
  have lo := room.low
  have enough : j+32 ≤ (M.write j v.toBytes).size := by
    rw [Mem.size_write_of_size rfl aligned (B256.length_toBytes v)]
    exact (OwnerEvm.memExtSize_ge M.size j 32).resolve_right (by decide)
  have fp : Bytes.toB256 ((M.write j v.toBytes).read 64 32).1 = Nat.toB256 j := by
    rw [read_write_disj room.wf (Or.inl (by omega))]
    exact room.free
  have a := write_aligned aligned j v
  refine Halts.split _ (hc.trans (by omega)) fun g eq => ?_
  hby rx_mstoreN (M := M) (i' := j) (v := v) st rfl rfl rfl
  hpay 36
  hwalk 3
  hby rx_jump (fs := prog) (j := 55) (g := t_01d0_c55) rfl
  hwalk 2
  hby rx_mloadN (M := M.write j v.toBytes) (i' := 64) (v := Nat.toB256 j)
    rfl rfl a (by omega) fp (by wroom)
  hwalk 4
  refine Halts.returnIn (i' := j) (sz' := 32) st ?_ rfl a enough
  onorm
  omega

theorem emit (room : Room M j 32) (low : j ≤ M.size) (high : M.size ≤ 50000)
    (aligned : M.size % 32 = 0) (stack : S.length ≤ 4) (gas : 500 ≤ G) :
    ∃ d, SFunc.RunExact prog s (St b (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) M G)
      t_0203_c177 (.halted d) ∧ d.output = Sign.magic s := by
  suffices h : Halts prog s (St b (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) M G)
      t_0203_c177 by
    obtain ⟨d,r⟩ := h
    exact ⟨d,r, Sign.emit_magic ⟨j,room⟩ (_root_.Blanc.Lift.Init.Member.erase_exact r).cut⟩
  have lo := room.low
  hpay 22
  hwalk 2
  hby rx_mloadN (M := M) (i' := 64) (v := Nat.toB256 j)
    rfl rfl aligned (by omega) room.free (by wroom)
  hwalk 5
  exact writeMagic room low high aligned stack (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
