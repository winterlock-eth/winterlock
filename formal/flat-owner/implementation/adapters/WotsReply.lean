import FlatV.LiveEntry
import FlatV.D6Decode

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem readRoot (fork : CoveredFork s.benvStat.fork)
    (lo : 320 ≤ M.size) (al : M.size%32=0) (room : S.length ≤ 30) :
    SFunc.RunExact prog s (St b (Nat.toB256 256 :: Nat.toB256 288 :: tag :: S) M (G+56))
      t_04bf_c19 (.returned (St b (FlatSafeOwner.mword M 256 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt rfl (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 2
  refine rx_mloadN (i' := 256) rfl rfl al (by omega) rfl (by wroom) ?_
  owalk 3
  exact rx_ret

/-- The returned root occupies a single word. Decode, compare and leave
the verification helper with true and a free pointer of 288. -/
theorem reply {x y z a c d : B256} {root : Nat} (fork : CoveredFork s.benvStat.fork)
    (lo : 320 ≤ M.size) (al : M.size%32=0) (wf : Mem.Wf M)
    (fp : FlatSafeOwner.mword M 64 = Nat.toB256 256)
    (word : FlatSafeOwner.mword M 256 = Nat.toB256 root)
    (data : b.returnData = toU8 (be 32 root)) (room : S.length ≤ 5) :
    ∃ m, m.size = M.size ∧ Mem.Wf m ∧ FlatSafeOwner.mword m 64 = Nat.toB256 288 ∧
      SFunc.RunExact prog s (St b (0 :: x :: y :: z :: Nat.toB256 root :: a :: c :: d ::
        (args s ++ tag :: S)) M (G+181)) t_01cb_c7
        (.returned (St b (Nat.toB256 1 :: S) m G)) := by
  let m := M.write 64 (Nat.toB256 288).toBytes
  have size : m.size = M.size := Mem.size_write_word_of_le rfl (by omega)
  have read : FlatSafeOwner.mword m 256 = Nat.toB256 root := by
    unfold m FlatSafeOwner.mword
    mem_simp
    exact word
  refine ⟨m,size,by unfold m; mem_disch,by unfold m FlatSafeOwner.mword; mem_simp,?_⟩
  simp only [args,List.cons_append,List.nil_append]
  owalk 6
  refine rx_mloadN (i' := 64) rfl rfl al (by omega) fp (by wroom) ?_
  owalk 2
  rw [data,toU8_length,be_length]
  refine rx_not rfl (by wroom) ?_
  owalk 8
  refine rx_mstoreN (i' := 64) (c := 3) (M' := m) rfl rfl
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  owalk 8
  refine rx_callRet rfl (readRoot fork (by omega) (by omega) (by wroom)) ?_
  rw [read]
  owalk 2
  simp only [B256.eqCheck,ite_true]
  owalk 15
  exact rx_ret

/-- The outer ABI wrapper returns the exact 32-byte true word. -/
theorem finish (lo : 320 ≤ M.size) (al : M.size%32=0) (wf : Mem.Wf M)
    (fp : FlatSafeOwner.mword M 64 = Nat.toB256 288) :
    ∃ post, SFunc.RunExact prog s (St b [Nat.toB256 1,tag] M (G+47))
      t_004b_c22 (.halted post) ∧ post.output = toU8 (be 32 1) ∧ post.error = b.error := by
  let m := M.write 288 (Nat.toB256 1).toBytes
  have size : m.size = M.size := Mem.size_write_word_of_le rfl (by omega)
  have read : FlatSafeOwner.mword m 64 = Nat.toB256 288 := by
    unfold m FlatSafeOwner.mword
    mem_simp
    exact fp
  have out : (m.read 288 32).1 = toU8 (be 32 1) := by
    unfold m
    rw [read_write_word wf]
  let r := ((St b [tag] m G).memRead 288 32).2.withOutput (toU8 (be 32 1))
  refine ⟨r,?_,rfl,rfl⟩
  owalk 2
  refine rx_mloadN (i' := 64) rfl rfl al (by omega) fp (by wroom) ?_
  owalk 4
  refine rx_mstoreN (i' := 288) (c := 3) (M' := m) rfl rfl
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  owalk 4
  refine rx_mloadN (i' := 64) rfl size al (by omega) read (by wroom) ?_
  owalk 4
  refine rx_return ?_ out
  rw [St.extCost_eq size]
  change calculateMemoryGasCost (memExtSize M.size 288 32) - _ = _
  rw [memExtSize_of_le al (by omega),Nat.sub_self]

end Blanc.Lift.D6Profile.Live
