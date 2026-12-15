import FlatV.UpdateWriteFields
import FlatV.LiveActiveGate

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f hp ptr G pad : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem locate {x y a c t e oldRoot dest : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (288+managerSpace)) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (high : f ≤ 80000) (aligned : M.size%32=0) (af : (f+pad)%32=0)
    (small : pad < 32) (headHi : hp+96 ≤ f) (stack : S.length ≤ 24) (gas : 6000 ≤ G)
    (rest : ∀ (u : Devm) (m : Mem) g k, (∀ a, u.getCode a = b.getCode a) →
      m.size=f+128+pad → Room m (f+128) (160+managerSpace) → G ≤ g+6000 →
      Reaches prog s (St u (k :: Nat.toB256 ptr :: k :: Nat.toB256 f ::
        x :: a :: Nat.toB256 hp :: c :: t :: e :: oldRoot :: Nat.toB256 ptr :: dest :: tag :: S) m g)
        keyWrites P) :
    Reaches prog s (St b (x :: y :: a :: Nat.toB256 hp :: c :: t :: e :: oldRoot ::
      Nat.toB256 ptr :: dest :: tag :: S) M G) t_20f0_c143 P := by
  have wf := room.wf
  have low := room.low
  have wide := room.high
  have push := fork.rules_push0
  fpay 120
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl aligned (by omega) room.free (by wroom)
  fwalk 4
  fby rx_mstoreN (i' := 64) (c := 3) rfl rfl
    (by rw [memExtSize_of_le aligned (by omega), Nat.sub_self]) rfl
  fwalk 3
  have size0 : (M.write 64 (Bytes.toB256 [128] + Nat.toB256 f).toBytes).size = M.size :=
    scratchSize (by omega)
  rowMove size0 -> a0 atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 80
  fwalk 4
  rowMove a0 -> a1 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 2
  fby rx_exp rfl (by wroom)
  fwalk 7
  rowMove a1 -> a2 atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 80
  fwalk 5
  fby rx_mloadN (i' := hp+32) (by onorm; omega) a2 (by omega) (by omega) rfl (by wroom)
  fwalk 3
  rowMove a2 -> a3 atIndex (f+96) withSize (f+128+pad) padding pad
  have al : (f+128+pad)%32 = 0 := by omega
  fpay 200
  fwalk 9
  fby rx_mstoreN (i' := 0) (c := 3) rfl a3
    (by rw [memExtSize_of_le al (by omega), Nat.sub_self]) rfl
  fwalk 4
  fby rx_mstoreN (i' := 32) (c := 3) rfl ((scratchSize0 (by omega)).trans a3)
    (by rw [memExtSize_of_le al (by omega), Nat.sub_self]) rfl
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (c := 42) rfl rfl
    ((scratchSize32 (by omega)).trans a3) al (by omega) rfl rfl (by wroom)
  fwalk 3
  fby rx_mloadN (i' := f) (v := Nat.toB256 ptr) (by onorm) ((scratchSize32 (by omega)).trans a3)
    al (by omega) (by mem_simp) (by wroom)
  fwalk 3
  have zeroAdd (x : B256) : 0 + x = x := by
    rw [← toB256_toNat x]
    change Nat.toB256 0 + _ = _
    rw [add_eq,Nat.zero_add]
  rw [zeroAdd]
  refine rest _ _ _ _ (code_load s b (Nat.toB256 0)) ((scratchSize32 (by omega)).trans a3)
    ⟨by mem_disch,?_,by omega,by omega⟩ ?_
  case refine_2 => omega
  mem_simp
  onorm
  rw [Nat.add_comm]
  rw [List.sliceD, List.drop_zero, List.takeD_eq_take _ (by rw [B256.length_toBytes]),
    List.take_of_length_le (by rw [B256.length_toBytes]), B256.toB256_toBytes]

end Blanc.Lift.FlatSafeOwner.Live.Update
