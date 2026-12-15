import FlatV.VoteRightsMask
import FlatV.LiveRow
import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {G f i : Nat} {tag : B256}
    {r : RowData} {S : List B256} {P : Outcome → Prop}

private theorem maskAddress {x : Nat} (bound : x < 2^160) :
    (Nat.toB256 (2^160-1) &&& Nat.toB256 x) = Nat.toB256 x := by
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt bound]

private theorem accountCheck (fork : CoveredFork s.benvStat.fork)
    (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s)) (hk : Sign.kind s ≤ 2)
    (bound : r.rights < 256) (small : r.scope < 2^160) (nonzero : Sign.account s ≠ 0)
    (scope : r.scope = 0 ∨ r.scope = Sign.account s)
    (right : r.rights &&& (if Sign.kind s = 2 then 16 else 8) ≠ 0)
    (aligned : M.size%32=0) (size : M.size = i+320+30) (stack : S.length ≤ 20) (gas : 1000 ≤ G)
    (tail : ∀ g, G ≤ g+1000 → Reaches prog s (St b (rightArgs s i f (tag :: S)) M g) t_26c8_c47 P) :
    Reaches prog s (St b (Nat.toB256 i :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S)
      M G) t_25d5_c104 P := by
  have high := frame.room.high
  have addr := Sign.account_lt s
  have next : ∀ g, G ≤ g+500 → Reaches prog s
      (St b (Nat.toB256 0 :: rightArgs s i f (tag :: S)) M g) t_265a_c44 P :=
    fun g paid => rightsFlag fork outside frame vote hk bound right aligned size stack
      (by omega) (fun u hu => tail u (by omega))
  fpay 500
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 (i+128)) (i' := i) (by onorm) rfl aligned
    (by omega) frame.ptr (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 (Sign.account s)) (i' := f+32) (by onorm) rfl aligned
    (by omega) vote.account (by wroom)
  fwalk 5
  fby rx_and (maskAddress addr) (by wroom)
  fwalk 3
  fby rx_btz (by onorm; omega)
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 r.scope) (i' := i+192) (by onorm) rfl aligned
    (by omega) frame.scope (by wroom)
  fwalk 1
  fby rx_and (maskAddress small) (by wroom)
  rcases scope with blank | exactScope
  · rw [blank]
    fwalk 5
    fby rx_branchTo_succ (j := 44) (g := t_265a_c44) (by decide) rfl
    exact next _ (by omega)
  rw [exactScope]
  fwalk 5
  fby rx_btz (by onorm; omega)
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 (Sign.account s)) (i' := f+32) (by onorm; omega) rfl aligned
    (by omega) vote.account (by wroom)
  fwalk 1
  fby rx_and (maskAddress addr) (by wroom)
  fwalk 3
  fby rx_mloadN (v := Nat.toB256 r.scope) (i' := i+192) (by onorm; omega) rfl aligned
    (by omega) frame.scope (by wroom)
  fwalk 1
  fby rx_and (maskAddress small) (by wroom)
  rw [exactScope]
  fby rx_eq (v := Nat.toB256 1) (by unfold B256.eqCheck; rw [ite_eq_left rfl]; rfl) (by wroom)
  fwalk 1
  exact next _ (by omega)

/-- On a live row, the account, scope, right and lane checks leave the
vote and selected key available to the index computation. -/
theorem rights (fork : CoveredFork s.benvStat.fork)
    (room : Room M (f+192) (100000-192))
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s))
    (hk : Sign.kind s ≤ 2) (width : Sign.row s < 2^128)
    (era : words s b 0 % 2^64 = (stored s b (Sign.row s)).era)
    (epoch : rowHead (words s b) (Sign.row s) = (stored s b (Sign.row s)).epoch)
    (ok : Sign.Allowed s b) (size : M.size = f+192+30) (aligned : M.size%32=0)
    (high : f ≤ 1024) (stack : S.length ≤ 20) (gas : 35000 ≤ G)
    (tail : let i := f+192+320
      ∀ (c : Devm) (m : Mem) g, c.state = b.state → G ≤ g+35000 → m.size = i+320+30 →
        RowFrame m i 98000 (Sign.voter s b) →
        Sign.VoteAt s m f (Sign.asked s) (Sign.voteNonce s) →
        Reaches prog s (St c (Nat.toB256 (i+128) :: Nat.toB256 i ::
          Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) ::
          Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S) m g) t_26c8_c47 P) :
    Reaches prog s (St b (Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_25c6_c104 P := by
  have push := fork.rules_push0
  have wide := room.high
  have eq : Sign.voter s b = stored s b (Sign.row s) := by
    unfold Sign.voter lookupData
    simp only [stored] at era epoch ⊢
    rw [era,epoch]
    simp
  have bound : (Sign.voter s b).rights < 256 := by
    rw [eq]; exact Nat.mod_lt _ (by decide)
  have small : (Sign.voter s b).scope < 2^160 := by
    rw [eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨c,m,g,paid,state,sz,frame,keep,call⟩ :=
    row_lookup (tag := Nat.toB256 9685) (S := Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
      Nat.toB256 f :: tag :: S) (G := G-32) (pad := 30) (f := f+192) (n := 98000) (M := M)
      fork ⟨room.wf,room.free,room.low,by omega⟩ width era epoch (by omega) (by omega)
        (by omega) aligned (by omega) (by decide) (by wroom) (by omega)
  have frame' : RowFrame m (f+192+320) 98000 (Sign.voter s b) := eq.symm ▸ frame
  have vote' := vote.move keep
  rw [show G = G-32+32 by omega]
  fwalk 8
  fby rx_mloadN (v := Nat.toB256 (Sign.row s)) (i' := f) (by onorm) rfl aligned
    (by omega) vote.row (by wroom)
  fwalk 1
  fby rx_callRet rfl call
  exact accountCheck fork (by omega) frame' vote' hk bound small ok.caller ok.scope ok.right
    (by omega) (by omega) stack (by omega)
    (fun u hu => tail c m u state (by omega) (by omega) frame' vote')

end Blanc.Lift.FlatSafeOwner.Live.Vote
