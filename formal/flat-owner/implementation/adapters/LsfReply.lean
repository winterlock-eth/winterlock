import FlatV.LiveEntry
import FlatV.PackedProof
import FlatV.LivePrepare

namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}

/-- The post-call flag, RETURNDATASIZE, and the word copied at offset zero
are independently checked by the adapter. -/
theorem reply (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 20)
    (out : b.returnData = toU8 (be 32 1)) (size : M.size = 4736)
    (word : (M.read 0 32).1 = toU8 (be 32 1)) :
    ∃ post, SFunc.RunExact prog s (St b (1 :: S) M (G+57))
      (FlatSafeOwner.Live.tailAt 18 t_0085_c6) (.halted post) ∧ post.output = toU8 (be 32 1) ∧
        post.error = b.error ∧ post.gasLeft = G := by
  have push := fork.rules_push0
  have read : Bytes.toB256 (M.read 0 32).1 = Nat.toB256 1 := by rw [word,toB256_toU8_be]
  let m := M.write 0 (Nat.toB256 1).toBytes
  have sz : m.size = 4736 := by
    unfold m
    rw [Mem.size_write_of_size size (by decide) (B256.length_toBytes _)]
    rfl
  have h : ∀ o, SFunc.RunExact prog s (St b (Nat.toB256 0 :: Nat.toB256 32 :: S) m G) (.last .return_) o →
      SFunc.RunExact prog s (St b (1 :: S) M (G+57)) (FlatSafeOwner.Live.tailAt 18 t_0085_c6) o := by
    intro o done
    ostep
    refine rx_bs (by decide) ?_
    owalk 3
    rw [out]
    owalk 2
    refine rx_bs (by decide) ?_
    owalk 3
    refine rx_mloadN (i' := 0) rfl size (by decide) (by decide) read (by wroom) ?_
    owalk 2
    refine rx_mstoreN (i' := 0) (c := 3) rfl size (by decide) rfl ?_
    owalk 2
    exact done
  refine ⟨_,h _ (rx_return ?_ ?_),rfl,rfl,rfl⟩
  · rw [St.extCost_eq sz]; rfl
  · exact (Blanc.Mem.read_write_zero _ (by decide)).trans (toBytes_toB256 _)

end Blanc.Lift.LeanSphincsProfile
