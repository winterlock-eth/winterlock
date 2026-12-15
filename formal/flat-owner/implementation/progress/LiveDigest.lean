import FlatV.LiveDigestDomain

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start n : Nat}
  {tag : B256} {S : List B256}

private theorem digestCall (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1696) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1600)
    (mgr : CanManage s before (cdw s 4)) (same : b.state = before.state)
    (stack : S.length ≤ 14) (gas : 39000 ≤ G) (spent : start ≤ G+11000) :
    Reaches prog s (St b (Nat.toB256 2106 :: Nat.toB256 1696 :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 3 :: Nat.toB256 1826 :: Nat.toB256 0 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 126 t_0722_c5)
      (DigestOut before S start 50000 2688 0) := by
  obtain ⟨_,⟨u,m,word,g,left,state,sz,wm,fm,rfl⟩,call⟩ :=
    digestBody (f:=1600) (n:=64) (δ:=0) (z:=cdw s 4) (op:=3) (tag := Nat.toB256 1826) (G := G-8) (start := G-8) (budget := 38000)
      (S := Nat.toB256 0 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S)
      fork size wf fp (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
      ⟨mgr.width,mgr.era,mgr.epoch⟩ same (by wroom) (by omega) (by omega)
  refine ⟨_,⟨u,m,word,g-21,by omega,state,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet rfl call ?_
  rw [show g = g-21+21 by omega]
  owalk 6
  rw [show g-21+21-21 = g-21 by omega]
  exact rx_ret

private theorem digestRun (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1600) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1600)
    (mgr : CanManage s b (cdw s 4)) (stack : S.length ≤ 14) (gas : 50000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0a5c_c73 (DigestOut b S G 50000 2688 0) := by
  have push := fork.rules_push0
  fpay 6
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 200
  fwalk 5
  fwrite 0 memsz 1600 fee 3
  fwalk 4
  fwrite 32 memsz 1600 fee 3
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 1600) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 5
  fwrite 0 memsz 1600 fee 3
  fwalk 2
  fwrite 32 memsz 1600 fee 3
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 1600) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 120
  fwalk 1
  fby rx_mloadN (i' := 64) (v := Nat.toB256 1600) (n := 1600)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact fp) (by wroom)
  fwalk 6
  fwrite 1632 memsz 1600 fee 10
  fwalk 9
  fwrite 1664 memsz 1664 fee 6
  fwalk 9
  refine digestCall fork ?_ (by mem_disch) ?_ mgr ((row_state ..).trans (row_state ..))
    stack (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

/-- A fresh manager row admits the compiled retirement digest path. The
backward digest theorem fixes the exact statement and retained bytes. -/
theorem digest (fork : CoveredFork s.benvStat.fork)
    (space : Room M 1600 (digestSpace+n)) (size : M.size = 1600)
    (mgr : CanManage s b (cdw s 4)) (group : cdw s 36 < 2^64)
    (stack : S.length ≤ 14) (gas : 50000 ≤ G) :
    let w := sto b s.currentTarget
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+50000 ∧ u.state = b.state ∧ m.size = 2688 ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 2688 ∧ Keeps M m 1600 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S)
        M G) t_0a5c_c73 (.returned (St u (Nat.toB256 (retirementHash s (w 1)
          (lookupData w (cdw s 4)).stamp (oldEpoch w (cdw s 36))) :: S) m g)) := by
  obtain ⟨_,⟨u,m,word,g,paid,state,sz,wm,fm,rfl⟩,run⟩ :=
    digestRun (tag := tag) fork size space.wf space.free mgr stack gas
  obtain ⟨exactWord,_,keep⟩ := digest_bytes fork space mgr.width group
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have eq := (List.cons.inj exactWord).1
  subst word
  exact ⟨u,m,g,paid,state,sz,wm,fm,keep,run⟩

end Blanc.Lift.FlatSafeOwner.Live
