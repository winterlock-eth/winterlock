import FlatV.UpdateEntryStart

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G δ role start extra : Nat} {tag : B256} {S : List B256}

private theorem path (fork : CoveredFork s.benvStat.fork) (room : Room M f 2048)
    (lo : f ≤ M.size+32) (hi : M.size ≤ f+63) (upper : f+1536 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1536) δ extra) (valid : role ≤ 1) (fields : Edit.Fits s 68)
    (stack : S.length ≤ 16) (gas : 75000+extra ≤ G) (spent : start ≤ G+5000) :
    Reaches prog s (St b (Nat.toB256 (role+1) :: Nat.toB256 5018 :: Nat.toB256 0 ::
      Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_12fc_c19 (GrantOut b S start 80000 (f+1536) δ extra) := by
  have shift := fork.rules_shifts
  fpay 28
  fwalk 10
  refine initHeadRun (k:=tailAt 37 t_12fc_c19) fork room.wf room.free room.low lo hi
    (by omega) aligned align small (by wroom) (by omega) ?_
  intro m g paid size wm fm
  exact head fork size wm fm room.low upper align small mgr valid fields stack (by omega) (by omega)

theorem runDigest (fork : CoveredFork s.benvStat.fork) (room : Room M f 2048)
    (lo : f ≤ M.size+32) (hi : M.size ≤ f+63) (upper : f+1536 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+δ)%32=0) (small : δ<32)
    (mgr : Signer s b (cdw s 4) (f+1536) δ extra) (valid : role ≤ 1) (fields : Edit.Fits s 68)
    (stack : S.length ≤ 16) (gas : 80000+extra ≤ G) :
    Reaches prog s (St b (Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_12e9_c61
      (GrantOut b S G 80000 (f+1536) δ extra) := by
  have push := fork.rules_push0
  fpay 60
  fwalk 5
  rcases (show role = 0 ∨ role = 1 by omega) with rfl | rfl
  · fby rx_bz (by decide)
    fwalk 2
    fby rx_jump (fs:=prog) (j:=19) (g:=t_12fc_c19) rfl
    exact path (role:=0) fork room lo hi upper aligned align small mgr valid fields stack (by omega) (by omega)
  fby rx_bs (by decide)
  fwalk 2
  exact path (role:=1) fork room lo hi upper aligned align small mgr valid fields stack (by omega) (by omega)

/-- Either role reaches the exact update statement and retains all
previously allocated words, including unaligned verifier arguments. -/
theorem digest (fork : CoveredFork s.benvStat.fork) (room : Room M f 2048)
    (lo : f ≤ M.size) (hi : M.size ≤ f+63) (upper : f+1536 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+δ)%32=0) (small : δ<32)
    (mgr : FreshRow s b (cdw s 4)) (valid : role ≤ 1) (target : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (stack : S.length ≤ 16) (gas : 80000 ≤ G) :
    ∃ (v : Devm) (m : Mem) (g : Nat), G ≤ g+80000 ∧ v.state = b.state ∧ m.size = f+1536+δ ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 (f+1536) ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S) M G) t_12e9_c61
        (.returned (St v (Nat.toB256 (Edit.editHash s (words s b) role) :: S) m g)) := by
  obtain ⟨_,⟨e,offset,v,m,word,g,paid,state,sz,wm,fm,rfl⟩,run⟩ :=
    runDigest (tag:=tag) fork room (by omega) hi upper aligned align small (.checked mgr) valid fields stack gas
  obtain rfl : e = 0 := by omega
  obtain ⟨exactWord,_,keep⟩ := Edit.edit_digest_bytes (n:=0) fork mgr.width target valid ⟨room.wf,room.free,room.low,by have := room.high; unfold Edit.editDigestSpace; omega⟩
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have eq := (List.cons.inj exactWord).1
  subst word
  exact ⟨v,m,g,paid,state,sz,wm,fm,keep,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
