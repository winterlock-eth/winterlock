import FlatV.VoteEntryAbi

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem init : startMem.size = 96 ∧ Mem.Wf startMem ∧ mword startMem 64 = Nat.toB256 128 := by
  unfold startMem mword
  exact ⟨by rw [Mem.size_write_word_at]; rfl,by mem_disch,
    by rw [read_write_word Mem.wf_empty,toB256_toU8_be]⟩

private def copied (s : Sevm) := (startMem.write 128 (s.data.sliceD 100 66 0)).write 194 (Nat.toB256 0).toBytes

private theorem copied_size (s : Sevm) : (startMem.write 128 (s.data.sliceD 100 66 0)).size = 224 := by
  rw [Mem.size_write_of_size init.1 (by decide) (sliceD_length _ _ _ _)]
  rfl

private theorem copy (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 10) :
    SFunc.RunExact prog s (St b (Nat.toB256 128 :: Nat.toB256 66 :: Nat.toB256 100 :: tag :: S)
        startMem (G+70)) t_326e_c131 (.returned (St b (Nat.toB256 194 :: S) (copied s) G)) := by
  have push := fork.rules_push0
  owalk 4
  refine rx_calldatacopy (c := 24) ?_ rfl ?_
  · rw [St.extCost_eq init.1]; rfl
  owalk 5
  refine rx_mstoreN (i' := 194) (c := 6) rfl (copied_size s) rfl rfl ?_
  owalk 3
  exact rx_ret

def ReturnsMagic (s : Sevm) (b : Devm) (S : List B256) (G : Nat) (f : SFunc) (args : List B256) :=
  ∃ (u : Devm) (N : Mem) (g j : Nat), Room N j 32 ∧ j ≤ N.size ∧
      N.size ≤ 50000 ∧ N.size%32=0 ∧ 500 ≤ g ∧ SFunc.RunExact prog s (St b
        args startMem G) f (.returned (St u (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) N g))

theorem body32 (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = 0x1626ba7e)
    (stack : S.length ≤ 1) (gas : b.gasLeft ≤ G+10000) (bound : G ≤ b.gasLeft) (ok : Validates s b) :
    ReturnsMagic s b S (G+26) t_06f0_c79
      (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 (cdw s 4) :: tag :: S) := by
  let rest := Nat.toB256 0 :: Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
      Nat.toB256 (cdw s 4) :: tag :: S
  obtain ⟨sz,wf,fp⟩ := init
  obtain ⟨u,N,g,j,room,lo,hi,a,left,r⟩ := ok startMem G (Nat.toB256 1788) rest wf fp
    (by rw [sz]) (by omega) (by omega) (by simp [rest]; omega) gas bound
  simp only [Sign.asked,sel,ite_true] at r
  have push := fork.rules_push0
  refine ⟨u,N,g-35,j,room,lo,hi,a,by omega,?_⟩
  owalk 7
  refine rx_callRet rfl r ?_
  rw [show g = g-35+35 by omega,Nat.add_sub_cancel]
  unfold rest
  owalk 12
  onorm
  exact rx_ret

theorem body66 (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = 0x20c13b0b)
    (first : cdw s 4 = 64) (stack : S.length ≤ 1) (gas : b.gasLeft ≤ G+10000) (bound : G ≤ b.gasLeft)
    (ok : Validates s b) :
    ReturnsMagic s b S (G+218) t_0729_c81
      (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 66 ::
        Nat.toB256 100 :: tag :: S) := by
  let rest := Nat.toB256 0 :: Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
      Nat.toB256 66 :: Nat.toB256 100 :: tag :: S
  obtain ⟨sz,wf,fp⟩ := init
  have size : (copied s).size = 256 := by unfold copied; rw [Mem.size_write_word_at,copied_size]; decide
  have wf' : Mem.Wf (copied s) := by unfold copied; mem_disch
  have fp' : mword (copied s) 64 = Nat.toB256 128 := by unfold copied mword; mem_simp; exact fp
  have payload : ((copied s).read 128 66).1 = s.data.sliceD 100 66 0 := by
    unfold copied
    rw [read_write_disj (by mem_disch) (by left; decide),read_write_self wf (by rw [sliceD_length])]
  obtain ⟨u,N,g,j,room,lo,hi,a,left,r⟩ := ok (copied s) G (Nat.toB256 1926) rest wf' fp'
    (by rw [size]) (by omega) (by omega) (by simp [rest]; omega) gas bound
  have push := fork.rules_push0
  have hash : Bytes.keccak ((copied s).read 128 66).1 = Nat.toB256 (Sign.asked s) := by
    rw [keccak_eq,payload,Sign.asked,sel,ite_eq_right (by decide),slicePtr,sliceWord,first]
    rfl
  refine ⟨u,N,g-37,j,room,lo,hi,a,by omega,?_⟩
  owalk 6
  refine rx_bs (by decide) ?_
  owalk 5
  refine rx_mloadN (v := Nat.toB256 128) (i' := 64) rfl sz (by decide) (by decide) fp (by wroom) ?_
  owalk 5
  refine rx_callRet rfl (copy fork (by wroom)) ?_
  owalk 2
  refine rx_mloadN (v := Nat.toB256 128) (i' := 64) rfl size (by decide) (by decide) fp' (by wroom) ?_
  owalk 4
  refine rx_keccakN (i' := 128) (sz' := 66) (c := 48) rfl rfl size (by decide) (by decide) rfl hash (by wroom) ?_
  owalk 3
  refine rx_callRet rfl r ?_
  rw [show g = g-37+37 by omega,Nat.add_sub_cancel]
  unfold rest
  owalk 13
  onorm
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Vote
