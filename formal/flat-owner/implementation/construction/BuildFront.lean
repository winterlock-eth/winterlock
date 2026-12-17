import FlatV.InitArgs
import FlatV.InitCalls
import OwnerEvm.Fwd
import Blanc.Lift.Deploy

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000

private def start := Mem.empty.write 64 (Nat.toB256 128).toBytes

private theorem start_size : start.size = 96 := by
  unfold start
  rw [Mem.size_write_word_at]
  rfl

private theorem copied_size (pk : Nat) :
    (start.write 128 (args pk)).size = 192 := by
  rw [Mem.size_write_of_size start_size (by decide) (args_len pk)]
  rfl

/-- The prologue's memory is `buf`: the free-pointer load in between
extends nothing. -/
private theorem buf_eq (pk : Nat) :
    buf (args pk) = (start.write 128 (args pk)).write 64 (Nat.toB256 192).toBytes := by
  unfold buf
  rw [← read_snd, Mem.read_snd_eq_self (by rw [memExtSize_of_le (by rw [← start, start_size])
    (by rw [← start, start_size])])]
  rfl

theorem buf_size (pk : Nat) : (buf (args pk)).size = 192 := by
  rw [buf_eq, Mem.size_write_word_at, copied_size]
  rfl

/-- Execute the nonpayable constructor prologue, copying exactly the two ABI
words, and call the decoder. -/
theorem build_front {s : Sevm} {b : Devm} {pk : Nat}
    (image : s.code = creation (args pk)) (_fork : CoveredFork s.benvStat.fork)
    (zero : s.value = 0) {G : Nat} {u post : Devm}
    (a : SFunc.RunExact prog s (St b [Nat.toB256 128, Nat.toB256 192, Nat.toB256 46]
      (buf (args pk)) G) t_09c0_c11 (.returned u))
    (tail : SFunc.RunExact prog s u t_002e_c0 (.halted post)) :
    SFunc.RunExact prog s (St b [] Mem.empty (G+118)) t_0000_c0 (.halted post) := by
  have size := (congrArg ByteArray.size image).trans (creation_size pk)
  owalk 2
  refine rx_mstoreN (i' := 64) (n := 0) (c := 12) (M' := start) rfl rfl rfl rfl ?_
  owalk 4
  refine rx_bs (by rw [zero]; decide) ?_
  owalk 3
  refine rx_mloadN (i' := 64) (n := 96) (v := Nat.toB256 128)
    rfl start_size (by decide) (by decide) ?_ (by decide) ?_
  · unfold start
    rw [read_write_word Mem.wf_empty, toB256_toU8_be]
  ostep
  refine rx_codesize (by decide) ?_
  rw [size]
  owalk 4
  refine rx_codecopy (c := 18) (M' := start.write 128 (args pk)) ?_ ?_ ?_
  · rw [St.extCost_eq (n := 96) start_size]; decide
  · rw [image]
    exact congrArg (start.write 128) (window pk)
  owalk 5
  refine rx_mstoreN (i' := 64) (c := 3) (M' := buf (args pk))
    rfl (copied_size pk) rfl (buf_eq pk).symm ?_
  owalk 3
  exact rx_callRet rfl a tail

end Blanc.Lift.Init.Member
