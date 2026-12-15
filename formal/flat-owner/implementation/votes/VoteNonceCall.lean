import FlatV.VoteNonceReply

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {P : Outcome → Prop}

private theorem callNonce {x y z : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M 738 100000)
    (size : M.size = 800) (wire : (M.read 738 4).1 = [0xaf,0xfe,0xd0,0xe0])
    (ok : NonceAnswer s b) (stack : S.length ≤ 24) (gas : 600000 ≤ G) (bound : G < 2^256)
    (tail : ∀ u m g, Preserves b u → Room m 770 100000 → m.size = 800 → G ≤ g+502776 →
      Reaches prog s (St u (Nat.toB256 (Sign.nonce s) :: S) m g) t_1790_c25 P) :
    Reaches prog s (St b (Nat.toB256 G :: s.caller.toB256 :: Nat.toB256 738 ::
      Nat.toB256 4 :: Nat.toB256 738 :: Nat.toB256 32 :: x :: y :: z ::
      Nat.toB256 (Sign.nonce s+1) :: Nat.toB256 (Sign.nonce s) :: S) M G)
      (tailAt 25 t_16ec_c130) P := by
  obtain ⟨V,limit,answer⟩ := ok.answer
  have acc : accessCost s.caller.toB256.toAdr b.accessedAddresses ≤ 2600 := by unfold accessCost; split <;> decide
  obtain ⟨u,step,post,cost,code⟩ := staticcallAt (G := G) (V := V)
    (g := Nat.toB256 G) (t := s.caller.toB256) (ii := Nat.toB256 738)
    (is := Nat.toB256 4) (oi := Nat.toB256 738) (os := Nat.toB256 32)
    (S := x :: y :: z :: Nat.toB256 (Sign.nonce s+1) :: Nat.toB256 (Sign.nonce s) :: S)
    (out := toU8 (be 32 (Sign.nonce s+1))) (b := b) fork ok.depth (by wroom)
    (by rw [toNat_toB256',Nat.mod_eq_of_lt bound]) size (by decide) (by decide) (by decide)
    (by rw [toAdr_toB256]; exact ok.plain) (by rw [toAdr_toB256]; exact ok.regular)
    (by rw [toAdr_toB256]; change RunsAt _ _ _ (M.read 738 4).1 _ _; rw [wire]; exact answer)
    (by unfold except64th; omega) (by omega)
  let m := (M.extends [(738,4),(738,32)]).write 738 (toU8 (be 32 (Sign.nonce s+1)))
  have wf := room.wf
  have size' : m.size = 800 := by
    refine (Mem.size_write_of_size (len := 32) ?_ (by decide : 800 % 32 = 0)
      (by rw [toU8_length,be_length])).trans (memExtSize_of_le (by decide) (by decide))
    exact memExtsSize_two (j := 738) (t := 32) (by omega) (by omega) (by omega) |>.trans size
  have room' : Room m 738 100000 := by
    refine ⟨by unfold m; mem_disch,?_,by decide,by decide⟩
    unfold m
    mem_simp
    exact room.free
  have read : mword m 738 = Nat.toB256 (Sign.nonce s + 1) := by
    unfold m mword
    mem_simp
  fby rx_staticcall_at fork step post
  rw [List.take_of_length_le (by rw [toU8_length,be_length]; decide)]
  exact nonceReply (M := m) fork post.returnData room' size' read stack (by omega)
    (fun m g r sz h => tail u m g ⟨post.stor,code⟩ r sz (by omega))

private theorem maskCaller (s : Sevm) :
    (Nat.toB256 (2^160-1) &&& s.caller.toB256) = s.caller.toB256 := by
  have eq : s.caller.toB256 = Nat.toB256 (Sign.account s) := (toB256_toNat _).symm
  have bound := Sign.account_lt s
  rw [eq,and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : Sign.account s < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt bound]

theorem nonceCall (fork : CoveredFork s.benvStat.fork) (room : Room M 738 100000)
    (aligned : M.size%32=0) (lo : 738 ≤ M.size) (high : M.size ≤ 738+63)
    (ok : NonceAnswer s b) (stack : S.length ≤ 24) (gas : 610000 ≤ G) (bound : G < 2^256)
    (tail : ∀ u m g, Preserves b u → Room m 770 100000 → m.size = 800 → G ≤ g+503000 →
      Reaches prog s (St u (Nat.toB256 (Sign.nonce s) :: S) m g) t_1790_c25 P) :
    Reaches prog s (St b (Nat.toB256 (Sign.nonce s+1) :: Nat.toB256 (Sign.nonce s) :: S) M G)
      t_16ec_c130 P := by
  let sel := Nat.toB256 0xaffed0e000000000000000000000000000000000000000000000000000000000
  let m := M.write 738 sel.toBytes
  have wf := room.wf
  have size : M.size = 768 ∨ M.size = 800 := by omega
  have size' : m.size = 800 := by
    unfold m
    rw [Mem.size_write_word_at]
    rcases size with h | h <;> rw [h] <;> decide
  have cost : 3 + (calculateMemoryGasCost (memExtSize M.size 738 32) -
      calculateMemoryGasCost M.size) ≤ 6 := by
    rcases size with h | h <;> rw [h] <;> decide
  have room' : Room m 738 100000 := by
    refine ⟨by unfold m; mem_disch,?_,by decide,by decide⟩
    unfold m
    mem_simp
    exact room.free
  have wire : (m.read 738 4).1 = [0xaf,0xfe,0xd0,0xe0] := by
    unfold m
    mem_simp
    decide +kernel
  have shift := fork.rules_shifts
  fpay 36
  fwalk 1
  fby rxCaller (by wroom)
  fwalk 1
  fby rx_and (maskCaller s) (by wroom)
  fwalk 2
  fby rx_mloadN (i' := 64) rfl rfl aligned (by omega) room.free (by wroom)
  fwalk 6
  refine Reaches.pay _ (cost.trans (by omega)) fun g eq => ?_
  fby rx_mstoreN (i' := 738) (M' := m) rfl rfl rfl rfl
  fpay 32
  fwalk 4
  fby rx_mloadN (i' := 64) rfl size' (by decide) (by decide) room'.free (by wroom)
  fwalk 6
  exact callNonce fork room' size' wire ok stack (by omega) (by omega)
    (fun u m g st r sz paid => tail u m g st r sz (by omega))

end Blanc.Lift.FlatSafeOwner.Live.Vote
