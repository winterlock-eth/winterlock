import FlatV.UpdateAdvanceFinish

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b before : Devm} {M : Mem} {f pad G start slot : Nat}
    {ptr dest tag : B256} {S : List B256}

private theorem length (f : Nat) :
    Nat.toB256 (2^256-32 + (2^256 + (f+480) - (f+96))) = Nat.toB256 352 := by
  rw [show 2^256-32 + (2^256 + (f+480) - (f+96)) = 2^256 + (2^256 + 352) by omega, ← toB256_mod]
  rfl

private theorem nextCount {x : Nat} (fork : CoveredFork s.benvStat.fork)
    (bound : x+1 < 2^64) (stack : S.length ≤ 64) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: tag :: S) M (G+59)) t_3546_c119
      (.returned (St b (Nat.toB256 (x+1) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 9
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 7
  onorm
  rw [Nat.add_comm 1 x]
  exact rx_ret

theorem advanceTail (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (size : M.size = f+480+pad)
    (room : Room M (f+96) 0)
    (hi : f≤78000) (af : (f+pad)%32=0) (small : pad<32)
    (code : ∀ i, b.getCode i=before.getCode i)
    (count : sto b s.currentTarget (slot+1)/2^64%2^64+1 < 2^64)
    (stack : S.length ≤ 36) (gas : 75000 ≤ G) (spent : start ≤ G+45000) :
    Reaches prog s (St b (Nat.toB256 (f+480) :: Nat.toB256 slot :: Nat.toB256 f ::
      ptr :: dest :: tag :: S) M G) t_1d5c_c98 (AdvancedTo before start f pad S) := by
  obtain ⟨wf,fp,lo,_⟩ := room
  have al : (f+480+pad)%32=0 := by omega
  have shift := fork.rules_shifts
  fpay 230
  fwalk 3
  fby rx_mloadN (i' := 64) rfl size al (by omega) fp (by wroom)
  fwalk 6
  onorm
  have sz := length f
  simp only [Nat.reducePow,Nat.reduceSub] at sz
  rw [sz]
  fby rx_mstoreN (i' := f+96) (c := 3) (by onorm) size
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (n := f+480+pad) (c := 3) rfl (by rowSize)
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 1
  fby rx_mloadN (i' := f+96) (v := Nat.toB256 352) (n := f+480+pad)
    (by onorm) (by rowSize) al (by omega) (by mem_simp) (by wroom)
  fwalk 4
  fby rx_keccakN (i' := f+128) (sz' := 352) (n := f+480+pad) (c := 96)
    (by onorm) rfl (by rowSize) al (by omega) rfl rfl (by wroom)
  fwalk 1
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 20
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 160
  fwalk 10
  have ne : (slot+1)%2^256 ≠ slot%2^256 := by omega
  onorm
  have cut (x : Nat) : x % 2^256 % 2^64 = x % 2^64 := by omega
  simp only [Nat.reducePow] at cut
  simp only [sto_afterSstore,mask64,Nat.reducePow,cut]
  simp only [Nat.reducePow] at ne count
  simp only [ite_eq_right ne]
  fby rx_callRet rfl (nextCount fork count (by wroom))
  refine advanceFinish fork write (by rowSize) ?_ hi af small ?_ stack (by omega) (by omega)
  · unfold mword
    mem_simp
  · intro j
    simp only [code_load,code_store,code]

end Blanc.Lift.FlatSafeOwner.Live.Update
