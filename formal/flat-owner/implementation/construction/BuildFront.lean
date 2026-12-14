import FlatV.InitArgs
import OwnerEvm.Fwd
import Blanc.Lift.Deploy

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000

private def start := Mem.empty.write 64 (Nat.toB256 128).toBytes

private theorem copied_size (p : Profile) (pk : Nat) :
    (start.write 128 (args p pk)).size = 384 := by
  rw [Mem.size_write_of_size (n := 96) rfl (by decide) (args_len p pk)]
  rfl

theorem buf_size (p : Profile) (pk : Nat) : (buf (args p pk)).size = 384 := by
  change ((start.write 128 (args p pk)).write 64 (Nat.toB256 384).toBytes).size = 384
  rw [Mem.size_write_word_at, copied_size]
  rfl

/-- Execute the nonpayable constructor prologue, copying exactly the eight ABI words. -/
theorem build_front {s : Sevm} {b : Devm} {p : Profile} {pk : Nat}
    (image : s.code = creation (args p pk)) (_fork : CoveredFork s.benvStat.fork)
    (zero : s.value = 0) {G : Nat} {u post : Devm}
    (a : SFunc.RunExact prog s (St b [Nat.toB256 128, Nat.toB256 384, Nat.toB256 46]
      (buf (args p pk)) G) t_09b5_c7 (.returned u))
    (tail : SFunc.RunExact prog s u t_002e_c0 (.halted post)) :
    SFunc.RunExact prog s (St b [] Mem.empty (G+154)) t_0000_c0 (.halted post) := by
  have size := (congrArg ByteArray.size image).trans (creation_size p pk)
  owalk 2
  refine rx_mstoreN (i' := 64) (n := 0) (c := 12) (M' := start) rfl rfl rfl rfl ?_
  owalk 4
  refine rx_bs (by rw [zero]; decide) ?_
  owalk 3
  refine rx_mloadN (i' := 64) (n := 96) (v := Nat.toB256 128)
    rfl rfl (by decide) (by decide) ?_ (by decide) ?_
  · unfold start
    rw [read_write_word Mem.wf_empty, toB256_toU8_be]
  ostep
  refine rx_codesize (by decide) ?_
  rw [size]
  owalk 4
  refine rx_codecopy (c := 54) (M' := start.write 128 (args p pk)) ?_ ?_ ?_
  · rw [St.extCost_eq (n := 96) rfl]; decide
  · rw [image]
    exact congrArg (start.write 128) (window p pk)
  owalk 5
  refine rx_mstoreN (i' := 64) (c := 3) (M' := buf (args p pk))
    rfl (copied_size p pk) rfl rfl ?_
  owalk 3
  exact rx_callRet rfl a tail

end Blanc.Lift.Init.Member
