import FlatV.LsfRuns
import FlatV.AdapterChild
import FlatV.LsfReply

namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b : Devm} {G : Nat} {S : List B256}

private theorem storedSize (s : Sevm) :
    ((startMem.write 0 (Nat.toB256 (cdw s 68)).toBytes).write 32
      (Nat.toB256 (cdw s 100)).toBytes).size = 96 := by
  rw [Mem.size_write_of_size (Mem.size_write_of_size startSize (by decide)
    (B256.length_toBytes _)) (by decide) (B256.length_toBytes _)]
  rfl

theorem payload_size (s : Sevm) : (payload s startMem).size = 4736 := by
  unfold payload
  rw [Mem.size_write_of_size (storedSize s) (by decide) (sliceD_length ..)]
  rfl

private def remaining (s : Sevm) :=
  Nat.toB256 0 :: (args s ++ [Nat.toB256 64,Nat.toB256 0x4cb63b89])

private theorem pack {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (params : cdw s 36 = 0) (index : cdw s 132 = 0) (ht : cdw s 164 = 0)
    (len : cdw s 228 = 4660)
    (tail : SFunc.RunExact prog s (St b (Nat.toB256 G :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 0 :: Nat.toB256 4724 :: Nat.toB256 0 :: Nat.toB256 32 :: remaining s)
      (payload s startMem) G) (FlatSafeOwner.Live.tailAt 17 t_0085_c6) o) :
    SFunc.RunExact prog s (St b (remaining s) startMem (G+1015)) t_0062_c6 o := by
  have push := fork.rules_push0
  simp only [remaining,args,List.cons_append,List.nil_append] at tail ⊢
  owalk 8
  refine rx_bs (by rw [params,index,ht]; decide) ?_
  owalk 5
  refine rx_bs (by rw [len]; decide) ?_
  owalk 3
  refine rx_mstoreN (i' := 0) (c := 3) rfl startSize (by decide) rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 32) (c := 3) rfl
    (Mem.size_write_of_size startSize (by decide) (B256.length_toBytes _)) (by decide) rfl ?_
  owalk 3
  refine rx_calldatacopy (c := 918) ?_ rfl ?_
  · rw [St.extCost_eq (storedSize s)]; rfl
  owalk 6
  exact tail

private theorem invoke {M : Mem} (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (gas : 200000 ≤ G) (high : G < 2^256)
    (mem : M.size = 4736)
    (code : b.state.getCode (Nat.toB256 (cdw s 4)).toAdr = LeanSphincsFVerifier.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 (cdw s 4)).toAdr = false)
    (run : Runs s LeanSphincsFVerifier.code (M.read 0 4724).1
      (toU8 (be 32 1)) 96703) :
    ∃ post, SFunc.RunExact prog s (St b (Nat.toB256 G :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 0 :: Nat.toB256 4724 :: Nat.toB256 0 :: Nat.toB256 32 :: remaining s)
      M G) (FlatSafeOwner.Live.tailAt 17 t_0085_c6)
        (.halted post) ∧ post.output = toU8 (be 32 1) ∧ post.error = b.error ∧
        post.gasLeft = G - accessCost (Nat.toB256 (cdw s 4)).toAdr b.accessedAddresses - 96703 - 57 := by
  obtain ⟨d,step,post,err,left,enough⟩ :=
    verifier_child (S := remaining s) (ii := Nat.toB256 0) (is := Nat.toB256 4724)
      (oi := Nat.toB256 0) (os := Nat.toB256 32) (M := M)
      (t := Nat.toB256 (cdw s 4)) (b := b) (V := 96703)
      fork depth (by simp [remaining,args]) gas high (by decide)
      (by rw [mem]) (by rw [mem]; decide) (by rw [mem]; decide)
      rfl code (by decide +kernel) ordinary run
  let m := (M.extends [(0,4724),(0,32)]).write 0 ((toU8 (be 32 1)).take 32)
  have size : m.size = 4736 := by
    refine (Mem.size_write_of_size (len := 32) (n := 4736) ?_ (by decide) (by decide)).trans
      (memExtSize_of_le (by decide) (by decide))
    change memExtsSize M.size [(0,4724),(0,32)] = 4736
    rw [mem]
    exact memExtsSize_two (i:=0) (s:=4724) (j:=0) (t:=32) (by decide) (by decide) (by decide)
  have word : (m.read 0 32).1 = toU8 (be 32 1) := by
    unfold m
    rw [List.take_of_length_le (by decide)]
    exact Blanc.Mem.read_write_zero _ (by decide)
  obtain ⟨u,h,out,clean,cost⟩ := reply (G := d.gasLeft-57) (S := remaining s)
    fork (by simp [remaining,args]) post.returnData size word
  rw [Nat.sub_add_cancel (by omega : 57 ≤ d.gasLeft)] at h
  refine ⟨u,?_,out,clean.trans err,by rw [cost,left]⟩
  refine rx_staticcall_at fork step post ?_
  rw [show (Nat.toB256 0).toNat = 0 from rfl,show (Nat.toB256 4724).toNat = 4724 from rfl,
    show (Nat.toB256 32).toNat = 32 from rfl]
  exact h

/-- Write the exact packed input, invoke the deployed dependency, check the
reply and return true. GAS is charged before applying the 63/64 rule. -/
theorem verified (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (gas : 200000 ≤ G) (high : G < 2^256)
    (params : cdw s 36 = 0) (index : cdw s 132 = 0) (ht : cdw s 164 = 0)
    (len : cdw s 228 = 4660)
    (code : b.state.getCode (Nat.toB256 (cdw s 4)).toAdr = LeanSphincsFVerifier.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 (cdw s 4)).toAdr = false)
    (run : Runs s LeanSphincsFVerifier.code ((payload s startMem).read 0 4724).1
      (toU8 (be 32 1)) 96703) :
    ∃ post, SFunc.RunExact prog s (St b (remaining s) startMem (G+1015)) t_0062_c6
        (.halted post) ∧ post.output = toU8 (be 32 1) ∧ post.error = b.error ∧
        post.gasLeft = G - accessCost (Nat.toB256 (cdw s 4)).toAdr b.accessedAddresses - 96703 - 57 := by
  obtain ⟨u,h,out,clean,cost⟩ := invoke (b := b) fork depth gas high (payload_size s) code ordinary run
  exact ⟨u,pack fork params index ht len h,out,clean,cost⟩

end Blanc.Lift.LeanSphincsProfile
