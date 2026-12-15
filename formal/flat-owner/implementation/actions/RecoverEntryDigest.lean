import FlatV.RecoverEntryStart

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

private theorem path (fork : CoveredFork s.benvStat.fork) (room : Room M f 2048)
    (lo : f ≤ M.size+32) (hi : M.size ≤ f+63) (upper : f+1440 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1440) δ extra) (valid : role ≤ 1) (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (stack : S.length ≤ 16) (gas : 75000+extra ≤ G) (spent : start ≤ G+5000) :
    Reaches prog s (St b (Nat.toB256 (4+role) :: Nat.toB256 1922 :: Nat.toB256 0 ::
      Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0c6c_c12 (GrantOut b S start 80000 (f+1440) δ extra) := by
  fpay 1
  fwalk 1
  refine initHeadRun (k:=tailAt 28 t_0c6c_c12) fork room.wf room.free room.low lo hi
    (by omega) aligned align small (by wroom) (by omega) ?_
  intro m g paid size wm fm
  exact head fork size wm fm room.low upper align small mgr valid era heir stack (by omega) (by omega)

theorem runDigest (fork : CoveredFork s.benvStat.fork) (room : Room M f 2048)
    (lo : f ≤ M.size+32) (hi : M.size ≤ f+63) (upper : f+1440 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1440) δ extra) (valid : role ≤ 1) (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (stack : S.length ≤ 16) (gas : 80000+extra ≤ G) :
    Reaches prog s (St b (Nat.toB256 role :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0c59_c68
      (GrantOut b S G 80000 (f+1440) δ extra) := by
  have push := fork.rules_push0
  fpay 60
  fwalk 5
  rcases (show role = 0 ∨ role = 1 by omega) with rfl | rfl
  · fby rx_bz (by decide)
    fwalk 2
    fby rx_jump (fs:=prog) (j:=12) (g:=t_0c6c_c12) rfl
    exact path (role:=0) fork room lo hi upper aligned align small mgr valid era heir stack (by omega) (by omega)
  fby rx_bs (by decide)
  fwalk 2
  exact path (role:=1) fork room lo hi upper aligned align small mgr valid era heir stack (by omega) (by omega)

/-- Either role reaches the exact recover statement and retains all
previously allocated words, including unaligned verifier arguments. -/
theorem digest (fork : CoveredFork s.benvStat.fork) (room : Room M f 2048)
    (lo : f ≤ M.size) (hi : M.size ≤ f+63) (upper : f+1440 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+δ)%32=0) (small : δ<32)
    (mgr : FreshRow s b (cdw s 4)) (valid : role ≤ 1) (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (stack : S.length ≤ 16) (gas : 80000 ≤ G) :
    ∃ (v : Devm) (m : Mem) (g : Nat), G ≤ g+80000 ∧ v.state = b.state ∧ m.size = f+1440+δ ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 (f+1440) ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 role :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0c59_c68
        (.returned (St v (Nat.toB256 (Reset.resetHash s (words s b) role) :: S) m g)) := by
  obtain ⟨_,⟨e,offset,v,m,word,g,paid,state,sz,wm,fm,rfl⟩,run⟩ :=
    runDigest (tag:=tag) fork room (by omega) hi upper aligned align small (.checked mgr) valid era heir stack gas
  obtain rfl : e = 0 := by omega
  obtain ⟨exactWord,_,keep,_⟩ := Reset.digest (u:=0) fork room mgr.width valid
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have eq := (List.cons.inj exactWord).1
  subst word
  exact ⟨v,m,g,paid,state,sz,wm,fm,keep,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
