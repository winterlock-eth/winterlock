import FlatV.VoteAllocateCall

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256}

private theorem slot {x y : B256} {F : SFunc} {P : Outcome → Prop} {j : Nat}
    (offset : x.toNat = j) (aligned : M.size%32=0) (lo : f ≤ M.size)
    (endWord : j+32 ≤ 65536) (near : j+32 ≤ f+672) (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → (M.write j y.toBytes).size%32=0 → f ≤ (M.write j y.toBytes).size →
      Reaches prog s (St b S (M.write j y.toBytes) g) F P) :
    Reaches prog s (St b (x :: y :: S) M G) (.next (.reg .mstore) F) P :=
  Reaches.write offset aligned (by omega) (by omega) gas
    (fun g h => k g h (write_aligned aligned j y) (lo.trans (write_ge aligned j y)))

private theorem lastSlot {a b1 c d t x lane : B256} {start : Nat}
    (atFree : f = if Sign.kind s = 2 then 450 else 770)
    (room : Room M f 100000) (aligned : M.size%32=0) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (hk : Sign.kind s ≤ 2) (stack : S.length ≤ 7) (gas : 500 ≤ G) (spent : start ≤ G+4500)
    (tail : CheckVote s b f start) (ptr : x.toNat = f+160)
    (eq : lane = Nat.toB256 (if Sign.kind s = 2 then 0 else Sign.kind s)) :
    let m := (((((M.write 64 (Nat.toB256 (f+192)).toBytes).write
      f (Nat.toB256 (Sign.row s)).toBytes).write (f+32) (Nat.toB256 (Sign.account s)).toBytes).write
      (f+64) (Nat.toB256 (Sign.asked s)).toBytes).write (f+96) (Sign.flag s).toBytes).write
      (f+128) (Sign.voteNonce s).toBytes
    m.size%32=0 → f ≤ m.size →
    Reaches prog s (St b (lane ::
      x :: Nat.toB256 f :: t :: Sign.voteNonce s :: Sign.flag s ::
      Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
      Nat.toB256 (Sign.kind s) :: a :: b1 :: c :: d :: tag :: S) m G) t_17f3_c26 (Allocated S) := by
  subst lane
  intro m al low
  have high : f ≤ 770 := by split at atFree <;> omega
  have mask : ∀ z : Nat, z < 256 → Nat.toB256 255 &&& Nat.toB256 z = Nat.toB256 z := by
    intro z hz
    rw [and_eq,Nat.mod_eq_of_lt (by decide : 255<2^256),Nat.mod_eq_of_lt (by omega : z<2^256),
      mask8,Nat.mod_eq_of_lt hz]
  fpay 40
  fwalk 2
  fby rx_and (mask (if Sign.kind s = 2 then 0 else Sign.kind s) (by split <;> omega)) (by wroom)
  fwalk 1
  refine Reaches.write ptr al (by omega) (by omega) (by omega) fun g h => ?_
  fpay 40
  fwalk 3
  exact allocateCall atFree room aligned lo hi stack (by omega) (by omega) tail

private theorem caller (s : Sevm) : Nat.toB256 1461501637330902918203684832716283019655932542975 &&&
    s.caller.toB256 = Nat.toB256 (Sign.account s) := by
  have low := Sign.account_lt s
  have bound : Sign.account s < 2^256 := by omega
  rw [← toB256_toNat s.caller.toB256]
  unfold Sign.account at *
  onorm
  rw [Nat.and_comm,and_160,Nat.mod_eq_of_lt low]

private theorem rowMask (hr : Sign.row s < 2^128) :
    Nat.toB256 (2^128-1) &&& Nat.toB256 (Sign.row s) = Nat.toB256 (Sign.row s) := by
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 2^128-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : Sign.row s < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt hr]

/-- Construct the vote in six consecutive words. Both paths branch to
the same checking routine, and its two return values are discarded. -/
theorem allocate (fork : CoveredFork s.benvStat.fork)
    (atFree : f = if Sign.kind s = 2 then 450 else 770)
    (room : Room M f 100000) (aligned : M.size%32=0) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (hr : Sign.row s < 2^128) (hk : Sign.kind s ≤ 2) (stack : S.length ≤ 7) (gas : 5000 ≤ G)
    (tail : CheckVote s b f G) :
    ∃ (u : Devm) (N : Mem) (g j : Nat), Room N j 32 ∧ j ≤ N.size ∧
      N.size ≤ 50000 ∧ N.size%32=0 ∧ 1000 ≤ g ∧
      SFunc.RunExact prog s (St b (Sign.voteNonce s :: Sign.flag s ::
        Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
        Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: Nat.toB256 (Sign.size s) ::
        Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) :: tag :: S) M G)
        t_1790_c25 (.returned (St u S N g)) := by
  suffices run : Reaches prog s (St b (Sign.voteNonce s :: Sign.flag s ::
        Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
        Nat.toB256 (Sign.kind s) :: Nat.toB256 (Sign.row s) :: Nat.toB256 (Sign.size s) ::
        Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) :: tag :: S) M G)
        t_1790_c25 (Allocated S) by
    obtain ⟨_,⟨u,N,g,j,sp,l,h,a,left,rfl⟩,r⟩ := run
    exact ⟨u,N,g,j,sp,l,h,a,left,r⟩
  have high : f ≤ 770 := by split at atFree <;> omega
  have low := room.low
  have push := fork.rules_push0
  have flag : ((Sign.flag s =? Nat.toB256 0) =? Nat.toB256 0) = Sign.flag s := by
    unfold Sign.flag
    split <;> rfl
  fpay 150
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl aligned (by omega) room.free (by wroom)
  fwalk 4
  rw [show Bytes.toB256 [192] = Nat.toB256 192 from rfl,add_eq,Nat.add_comm 192 f]
  refine slot (j := 64) rfl aligned lo (by omega) (by omega) (by omega) fun _ _ a0 l0 => ?_
  fpay 100
  fwalk 3
  fby rx_and (rowMask hr) (by wroom)
  fwalk 1
  refine slot (j := f) (by onorm) a0 l0 (by omega) (by omega) (by omega) fun _ _ a1 l1 => ?_
  fpay 100
  fwalk 2
  fby rx_caller (by wroom)
  fwalk 1
  fby rx_and (caller s) (by wroom)
  fwalk 1
  refine slot (j := f+32) (by onorm; omega) a1 l1 (by omega) (by omega) (by omega) fun _ _ a2 l2 => ?_
  fpay 100
  fwalk 4
  refine slot (j := f+64) (by onorm; omega) a2 l2 (by omega) (by omega) (by omega) fun _ _ a3 l3 => ?_
  fpay 100
  fwalk 4
  fby rx_iszero flag (by wroom)
  fwalk 1
  refine slot (j := f+96) (by onorm; omega) a3 l3 (by omega) (by omega) (by omega) fun _ _ a4 l4 => ?_
  fpay 100
  fwalk 4
  refine slot (j := f+128) (by onorm; omega) a4 l4 (by omega) (by omega) (by omega) fun _ _ a5 l5 => ?_
  fpay 100
  fwalk 4
  by_cases msg : Sign.kind s = 2
  · fby rx_bs (by rw [Sign.flag,ite_eq_left msg]; decide)
    fwalk 2
    exact lastSlot atFree room aligned lo hi hk stack (by omega) (by omega) tail
      (by onorm; omega) (by rw [ite_eq_left msg]; rfl) a5 l5
  fby rx_bz (by rw [Sign.flag,ite_eq_right msg]; rfl)
  fwalk 2
  fby rx_jump (fs := prog) (j := 26) (g := t_17f3_c26) rfl
  exact lastSlot atFree room aligned lo hi hk stack (by omega) (by omega) tail
    (by onorm; omega) (by rw [ite_eq_right msg]) a5 l5

end Blanc.Lift.FlatSafeOwner.Live.Vote
