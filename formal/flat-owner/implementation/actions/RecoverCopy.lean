import FlatV.RecoverCopyMemory
import FlatV.ResetCopy

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad u G : Nat} {tag : B256}
    {S : List B256}

/-- Copy the four plan words, including when a previous external call has
left the free pointer partway through a word. -/
theorem copy (fork : CoveredFork s.benvStat.fork) (room : Room M f (128+u))
    (near : f ≤ M.size+32) (upper : M.size ≤ f+63) (aligned : M.size%32=0)
    (hi : f≤80000) (af : (f+pad)%32=0) (small : pad<32)
    (lower : 164 ≤ s.data.length) (limit : s.data.length < 2^64)
    (era : cdw s 36 < 2^64) (row : cdw s 68 < 2^128)
    (stack : S.length ≤ 24) (gas : 6000 ≤ G) :
    ∃ m g, G ≤ g+6000 ∧ m.size=f+128+pad ∧ Room m (f+128) u ∧ Keeps M m f ∧
      Reset.PlanAt s m f ∧ SFunc.RunExact prog s
        (St b (Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3110_c92
        (.returned (St b (Nat.toB256 f :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_3110_c92 (fun o => ∃ (d : Devm), o = .returned d ∧
        G ≤ d.gasLeft+6000 ∧ d.memory.size = f+128+pad) by
    obtain ⟨_,⟨d,rfl,cost,size⟩,run⟩ := this
    obtain ⟨m,g,rfl,r,p,k,_⟩ := Reset.copy room (_root_.Blanc.Lift.Init.Member.erase_exact run)
    exact ⟨_,_,cost,size,r,k,p,run⟩
  have push := fork.rules_push0
  have lo := room.low
  fpay 400
  fwalk 6
  fby rx_slt (v := 0) (by
    unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 128)
    omega) (by wroom)
  fwalk 3
  fby rx_bs (by decide)
  fwalk 3
  fby rx_mloadN (i' := 64) rfl rfl aligned (by omega) room.free (by wroom)
  fwalk 12
  fby rx_bs (by onorm; split_ifs <;> first | omega | decide)
  fwalk 2
  onorm
  fby rx_mstoreN (i' := 64) (c := 3) rfl rfl
    (by rw [memExtSize_of_le aligned (by omega), Nat.sub_self]) rfl
  fwalk 3
  fby rx_callRet rfl (arg64 (off := 36) (by wroom) (by decide) era)
  fwalk 2
  have a := scratchSize (M := M) (i := 64) (w := Nat.toB256 (f+128)) (by omega)
  rowMove a -> a1 atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 120
  fwalk 5
  fby rx_callRet rfl (arg128 (off := 68) (by wroom) (by decide) row)
  fwalk 4
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 40
  fwalk 8
  rowMove a2 -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 45
  fwalk 1
  fby row_swap3
  fwalk 3
  fby row_swap3
  fwalk 2
  fby row_swap3
  fby rx_swap1
  fby row_swap3
  rowMove a3 -> a4 atIndex (f+96) withSize (f+128+pad) padding pad
  fpay 25
  fby rx_pop
  fby rx_swap2
  fby rx_swap1
  fby rx_pop
  refine ⟨_,⟨St _ _ _ _,rfl,?_,a4⟩,rx_ret⟩
  rw [St.gasLeft]
  omega

end Blanc.Lift.FlatSafeOwner.Live.Recover
