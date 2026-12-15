import FlatV.LiveDigestDomain
import FlatV.ConfigProof
import FlatV.LivePreserve

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b u : Devm} {M : Mem} {G start id : Nat}
    {tag : B256} {S : List B256}

private theorem statement (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2144) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2048)
    (mgr : CanManage s b (cdw s 4)) (same : u.state = b.state)
    (stack : S.length ≤ 16) (gas : 39000 ≤ G) (spent : start ≤ G+1000) :
    Reaches prog s (St u (Nat.toB256 2064 :: Nat.toB256 2144 :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 0 :: Nat.toB256 1922 :: Nat.toB256 0 :: Nat.toB256 (cdw s 228) ::
      Nat.toB256 id :: Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 123 t_0782_c5)
      (DigestOut b S start 40000 3136 0) := by
  obtain ⟨_,⟨v,m,word,g,left,state,sz,wm,fm,rfl⟩,call⟩ :=
    digestBody (f:=2048) (n:=64) (δ:=0) (z:=cdw s 4) (op:=0) (tag:=Nat.toB256 1922)
      (G:=G-8) (start:=G-8) (budget:=38000)
      (S:=Nat.toB256 0 :: Nat.toB256 (cdw s 228) :: Nat.toB256 id :: Nat.toB256 (cdw s 4) :: tag :: S)
      fork size wf fp (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
      ⟨mgr.width,mgr.era,mgr.epoch⟩ same (by wroom) (by omega) (by omega)
  refine ⟨_,⟨v,m,word,g-23,by omega,state,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet rfl call ?_
  rw [show g = g-23+23 by omega]
  owalk 7
  rw [Nat.add_sub_cancel]
  exact rx_ret

private theorem digestRun (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2048) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2048)
    (mgr : CanManage s b (cdw s 4)) (same : u.state = b.state)
    (stack : S.length ≤ 16) (gas : 40000 ≤ G) :
    Reaches prog s (St u (Nat.toB256 (cdw s 228) :: Nat.toB256 id ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0fba_c63 (DigestOut b S G 40000 3136 0) := by
  have push := fork.rules_push0
  fpay 200
  fwalk 8
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 8
  fby rx_mstoreN (i' := 2080) (c := 9) rfl size rfl rfl
  fwalk 5
  fby rx_mstoreN (i' := 2112) (n := 2112) (c := 6) rfl
    (by rw [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 3
  refine statement fork ?_ (by mem_disch) ?_ mgr same stack (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

/-- The two-word body and operation zero produce the administrator's
configuration statement. Existing row fields are retained for approval. -/
theorem digest (fork : CoveredFork s.benvStat.fork) (room : Room M 2048 1536)
    (size : M.size = 2048) (mgr : CanManage s b (cdw s 4)) (same : u.state = b.state)
    (flag : cdw s 228 ≤ 1) (stack : S.length ≤ 16) (gas : 40000 ≤ G) :
    ∃ (v : Devm) (m : Mem) (g : Nat), G ≤ g+40000 ∧ v.state = b.state ∧ m.size = 3136 ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 3136 ∧ Keeps M m 2048 ∧
      SFunc.RunExact prog s (St u (Nat.toB256 (cdw s 228) :: Nat.toB256 id ::
        Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0fba_c63
        (.returned (St v (Nat.toB256 (Config.configHash s (words s b) id) :: S) m g)) := by
  obtain ⟨_,⟨v,m,word,g,paid,state,sz,wm,fm,rfl⟩,run⟩ :=
    digestRun (tag := tag) (id := id) fork size room.wf room.free mgr same stack gas
  obtain ⟨exactWord,_,keep,_⟩ := Config.digest (u:=0) fork room mgr.width flag
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have pre : Preserves b u :=
    Preserves.before (u:=u) ⟨fun _ => rfl,fun _ _ => rfl⟩ same
  rw [show sto u s.currentTarget = words s b from pre.words_eq s] at exactWord
  have eq := (List.cons.inj exactWord).1
  subst word
  exact ⟨v,m,g,paid,state,sz,wm,fm,keep,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
