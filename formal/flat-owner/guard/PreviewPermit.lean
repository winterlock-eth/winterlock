import FlatV.PreviewLink

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {cfg : Input} {b d : Devm} {M : Mem} {G f n i : Nat} {tag : B256} {S : List B256}
    {l : Guard.Link} {prior : Guard.Word}

private theorem passed {flag j x y : B256} (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (flag :: j :: x :: y :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_04d6_c5 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s []
      (St b (j :: x :: y :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M g)
      t_04e6_c5 (.done (.returned d)) := by
  simp only [inputs,List.cons_append,List.nil_append] at p ⊢
  ow at p
  obr p with pass
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (returned ok p rfl).elim
  exact ⟨eqCheck_ne_zero pass,_,p⟩

def Check (s : Sevm) (b d : Devm) (f n : Nat) (l : Guard.Link)
    (stack : List B256) :=
  ∃ (b' : Devm) (m : Mem) (g : Nat), b'.state = b.state ∧ Room m (f+96) n ∧ Frame m f l ∧
    SFunc.RunCut prog s [] (St b' stack m g) t_04e6_c5 (.done (.returned d))

private theorem acceptance {flag : B256} (fork : CoveredFork s.benvStat.fork)
    (ok : Good d) (low : 128 ≤ f) (room : Room M (f+96) n) (words : Frame M f l)
    (p : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G) t_04b2_c4 (.done (.returned d))) :
    (l.acceptance = 0 ∨ permissions s b l.acceptance = true) ∧
    Check s b d f n l (Nat.toB256 f :: Nat.toB256 i :: Nat.toB256 prior.val :: Nat.toB256 0 ::
      (inputs cfg ++ tag :: S)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,_,hi⟩ := room
  obtain ⟨ctx,auth,acc⟩ := words
  unfold mword at ctx auth acc
  ow at p
  obrto p with zero
  swap
  · obtain ⟨_,_,p⟩ := passed (cfg:=cfg) ok p
    onorm at zero p
    have h := eqCheck_ne_zero zero
    rw [acc] at h
    have eq := congrArg B256.toNat h
    rw [B256.toNat_toB256_of_lt l.acceptance.isLt] at eq
    exact ⟨Or.inl (Fin.ext eq),_,(M.read (f+64) 32).2,_,rfl,⟨by mem_disch,fp,by omega,hi⟩,⟨ctx,auth,acc⟩,p⟩
  ow at p
  okec at p
  ow at p
  obr p with pass
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (returned ok p rfl).elim
  onorm at pass p
  simp only [read_snd,read_extend,acc,scratch,mask8] at pass p
  refine ⟨Or.inr (decide_eq_true ?_),_,_,_,loadState _,⟨by mem_disch,?_,by omega,hi⟩,⟨?_,?_,?_⟩,p⟩
  · omega
  · mem_simp
    exact fp
  · unfold mword
    mem_simp
    exact ctx
  · unfold mword
    mem_simp
    exact auth
  · unfold mword
    mem_simp
    exact acc

theorem permit (fork : CoveredFork s.benvStat.fork)
    (ok : Good d) (low : 128 ≤ f) (room : Room M (f+96) n) (words : Frame M f l)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 0 :: Nat.toB256 i ::
      Nat.toB256 prior.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G) t_0492_c4 (.done (.returned d))) :
    Guard.allowed (permissions s b) l = true ∧
    Check s b d f n l (Nat.toB256 f :: Nat.toB256 i :: Nat.toB256 prior.val :: Nat.toB256 0 ::
      (inputs cfg ++ tag :: S)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,_,hi⟩ := room
  obtain ⟨ctx,auth,acc⟩ := words
  unfold mword at ctx auth acc
  ow at p
  okec at p
  ow at p
  obrto p with enabled
  swap
  · exact (enabled (passed (cfg:=cfg) ok p).1).elim
  onorm at enabled p
  simp only [auth,scratch,mask8] at enabled p
  have next := acceptance (cfg:=cfg) (prior:=prior) (l:=l) (n:=n) fork ok low (p:=p)
  obtain ⟨either,b',m,g,same,proof⟩ := next
    ⟨by mem_disch,by mem_simp; exact fp,by omega,hi⟩
    ⟨by unfold mword; mem_simp; exact ctx,by unfold mword; mem_simp; exact auth,
      by unfold mword; mem_simp; exact acc⟩
  rw [loadState] at same
  rw [permissions_load] at either
  refine ⟨?_,b',m,g,same,proof⟩
  simp only [Guard.allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨decide_eq_true (by omega),either⟩

end Blanc.Lift.FlatTransactionGuard
