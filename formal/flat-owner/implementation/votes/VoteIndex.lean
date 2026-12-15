import FlatV.VoteIndexArithmetic

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {G f i asked idx : Nat} {tag : B256}
    {r : RowData} {S : List B256} {P : Outcome → Prop}

private theorem byteMask {x : Nat} (h : x < 256) :
    Nat.toB256 255 &&& Nat.toB256 x = Nat.toB256 x := by
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 255<2^256),
    Nat.mod_eq_of_lt (by omega : x<2^256),mask8,Nat.mod_eq_of_lt h]

private theorem startMask {x : Nat} (h : x < 2^64) :
    Nat.toB256 18446744073709551615 &&& Nat.toB256 x = Nat.toB256 x := by
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 18446744073709551615<2^256),
    Nat.mod_eq_of_lt (by omega : x<2^256),mask64,Nat.mod_eq_of_lt h]

/-- After both nonce bounds hold, construct the transaction lane index. -/
private theorem lane (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : Sign.VoteAt s M f asked (Sign.voteNonce s)) (hk : Sign.kind s ≤ 2)
    (tx : Sign.kind s ≠ 2) (startBound : r.start < 2^64)
    (lower : r.start ≤ Sign.nonce s)
    (upper : 2*(Sign.nonce s-r.start)+Sign.kind s < 2^64)
    (aligned : M.size%32=0) (inside : i+320 ≤ M.size) (high : M.size ≤ 50000)
    (stack : S.length ≤ 20) (gas : 1000 ≤ G)
    (tail : ∀ g, G ≤ g+1000 →
      Reaches prog s (St b (Nat.toB256 (2*(Sign.nonce s-r.start)+Sign.kind s) ::
        Nat.toB256 (i+128) :: Nat.toB256 i :: Nat.toB256 0 :: Nat.toB256 0 ::
        Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
        Nat.toB256 f :: tag :: S) M g) t_27ef_c50 P) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S) M G) t_276e_c49 P := by
  have lane := vote.which
  have n := vote.nonce
  simp only [Sign.voteNonce,ite_eq_right tx] at n lane
  have bound : Sign.nonce s < 2^256 := cdw_lt ..
  fpay 400
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 (Sign.kind s)) (i' := f+160) (by onorm; omega) rfl aligned
    (by omega) lane (by wroom)
  fwalk 1
  fby rx_and (byteMask (by omega : Sign.kind s < 256)) (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 r.start) (i' := i+224) (by onorm; omega) rfl aligned
    (by omega) frame.start (by wroom)
  fwalk 1
  fby rx_and (startMask startBound) (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 (Sign.nonce s)) (i' := f+128) (by onorm; omega) rfl aligned
    (by omega) n (by wroom)
  fwalk 4
  fby rx_callRet rfl (subWord lower bound (by wroom))
  fwalk 5
  fby rx_callRet rfl (twice (by omega : 2*(Sign.nonce s-r.start)<2^256) (by wroom))
  fwalk 5
  fby rx_callRet rfl (addWord (by omega : 2*(Sign.nonce s-r.start)+Sign.kind s<2^256) (by wroom))
  fwalk 4
  fby rx_jump (fs := prog) (j := 50) (g := t_27ef_c50) rfl
  exact tail _ (by omega)

/-- The reusable path leaves index zero. The tree path validates the nonce window
then computes the even or odd lane. Neither path writes memory. -/
theorem index (fork : CoveredFork s.benvStat.fork)
    (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : Sign.VoteAt s M f asked (Sign.voteNonce s)) (hk : Sign.kind s ≤ 2)
    (height : r.height ≤ 64) (startBound : r.start < 2^64) (idxOk : Sign.Index s r idx)
    (aligned : M.size%32=0) (inside : i+320 ≤ M.size) (high : M.size ≤ 50000)
    (stack : S.length ≤ 20) (gas : 10000 ≤ G)
    (tail : ∀ g, G ≤ g+10000 →
      Reaches prog s (St b (Nat.toB256 idx :: Nat.toB256 (i+128) :: Nat.toB256 i ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) ::
        Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S) M g) t_27ef_c50 P) :
    Reaches prog s (St b (Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S) M G) t_26c8_c47 P := by
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  have upper := Sign.index64 hk height idxOk
  fpay 500
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 r.height) (i' := i+256) (by onorm) rfl aligned
    (by omega) frame.height (by wroom)
  fwalk 3
  fby rx_and (byteMask (by omega : r.height < 256)) (by wroom)
  fwalk 2
  rcases idxOk with ⟨zero,notOne,rfl⟩ | ⟨nz,tx,lower,below,rfl⟩
  · fby rx_bs (by rw [zero]; decide)
    have which := vote.which
    have eq : (if Sign.kind s = 2 then 0 else Sign.kind s) = 0 := by split <;> omega
    rw [eq] at which
    fwalk 4
    fby rx_mloadN (v := Nat.toB256 0) (i' := f+160) (by onorm) rfl aligned
      (by omega) which (by wroom)
    fwalk 4
    fby rx_branchTo_succ (j := 50) (g := t_27ef_c50) (by decide) rfl
    exact tail _ (by omega)
  fby rx_bz (by onorm; omega)
  have msg := vote.message
  have n := vote.nonce
  simp only [Sign.voteNonce,Sign.flag,ite_eq_right tx] at msg n
  have bound : Sign.nonce s < 2^256 := cdw_lt ..
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 0) (i' := f+96) (by onorm; omega) rfl aligned
    (by omega) msg (by wroom)
  fwalk 2
  fby rx_btz rfl
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 r.start) (i' := i+224) (by onorm; omega) rfl aligned
    (by omega) frame.start (by wroom)
  fwalk 1
  fby rx_and (startMask startBound) (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 (Sign.nonce s)) (i' := f+128) (by onorm; omega) rfl aligned
    (by omega) n (by wroom)
  fwalk 4
  fby rx_btz (by onorm; omega)
  fwalk 5
  fby rx_mloadN (v := Nat.toB256 r.height) (i' := i+256) (by onorm; omega) rfl aligned
    (by omega) frame.height (by wroom)
  fwalk 4
  fby rx_callRet rfl (decrement nz height (by wroom))
  fwalk 2
  fby rx_and (byteMask (by omega : r.height-1 < 256)) (by wroom)
  fwalk 2
  fby rx_shl (v := Nat.toB256 (2^(r.height-1))) (by
    change Nat.toB256 1 <<< (Nat.toB256 (r.height-1)).toNat = _
    rw [shl_eq,toNat_toB256',Nat.mod_eq_of_lt (by omega : r.height-1 < 2^256),Nat.one_mul])
    shift (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 r.start) (i' := i+224) (by onorm; omega) rfl aligned
    (by omega) frame.start (by wroom)
  fwalk 1
  fby rx_and (startMask startBound) (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 (Sign.nonce s)) (i' := f+128) (by onorm; omega) rfl aligned
    (by omega) n (by wroom)
  fwalk 4
  fby rx_callRet rfl (subWord lower bound (by wroom))
  fwalk 6
  have limit : 2^(r.height-1) < 2^256 := Nat.pow_lt_pow_right (by decide) (by omega)
  fby rx_bs (by onorm; omega)
  exact lane outside frame vote hk tx startBound lower upper aligned inside high stack
    (by omega) (fun g h => tail g (by omega))

end Blanc.Lift.FlatSafeOwner.Live.Vote
