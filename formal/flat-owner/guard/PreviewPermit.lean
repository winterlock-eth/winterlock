import FlatV.PreviewCutoff

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 340000
variable {s : Sevm} {cfg : Input} {b d : Devm} {M : Mem} {G f n i : Nat} {tag : B256} {S : List B256}
    {l : Guard.Link} {prior : Guard.Prefix}

private theorem passed {flag h j x y z : B256} (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (flag :: h :: j :: x :: y :: z :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_05ac_c5 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s []
      (St b (h :: j :: x :: y :: z :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M g)
      t_05be_c5 (.done (.returned d)) := by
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
    SFunc.RunCut prog s [] (St b' stack m g) t_05be_c5 (.done (.returned d))

/-- MLOAD grows memory bookkeeping only. Share the frame proof across both permission checks. -/
private theorem extend (j : Nat) (room : Room M (f+96) n) (words : Frame M f l) :
    Room (M.read j 32).2 (f+96) n ∧ Frame (M.read j 32).2 f l := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨ctx,auth,acc⟩ := words
  refine ⟨⟨by mem_disch,?_,lo,hi⟩,?_,?_,?_⟩
  · rw [read_snd,read_extend,fp]
  all_goals unfold mword; rw [read_snd,read_extend]
  · exact ctx
  · exact auth
  · exact acc

private theorem second {flag : B256} (fork : CoveredFork s.benvStat.fork)
    (ok : Good d) (low : 128 ≤ f) (room : Room M (f+96) n) (words : Frame M f l)
    (p : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 l.height.val :: Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.root.val :: Nat.toB256 prior.stamp.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_059c_c4 (.done (.returned d))) :
    (l.acceptance = 0 ∨ permissions s b l.acceptance = true ∧
      Guard.timely (permissions s b) l.height l.acceptance = true) ∧
    Check s b d f n l (Nat.toB256 l.height.val :: Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.root.val :: Nat.toB256 prior.stamp.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) := by
  have hS := fork.shanghaiOnwards
  have hi := room.high
  have acc := words.acc
  unfold mword at acc
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=36) (by decide) rfl p
  onorm at a
  simp only [Nat.add_comm 64 f,acc] at a
  obtain ⟨ext,frame⟩ := extend (f+64) room words
  obtain ⟨_,_,_,_,rfl,same,left,words,yes⟩ := permitFact (height:=l.height) (key:=l.acceptance)
    fork low ext frame a
  obtain ⟨_,p⟩ := ric_dest p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_iszero step
  obtain ⟨pass,_,p⟩ := passed (cfg:=cfg) ok p
  refine ⟨Or.inr (yes ?_),_,_,_,same,left,words,p⟩
  exact eqCheck_eq_zero pass

private theorem acceptance (fork : CoveredFork s.benvStat.fork)
    (ok : Good d) (low : 128 ≤ f) (room : Room M (f+96) n) (words : Frame M f l)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 l.height.val :: Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.root.val :: Nat.toB256 prior.stamp.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_058e_c4 (.done (.returned d))) :
    (l.acceptance = 0 ∨ permissions s b l.acceptance = true ∧
      Guard.timely (permissions s b) l.height l.acceptance = true) ∧
    Check s b d f n l (Nat.toB256 l.height.val :: Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.root.val :: Nat.toB256 prior.stamp.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) := by
  have hi := room.high
  have acc := words.acc
  unfold mword at acc
  ow at p
  obtain ⟨ext,frame⟩ := extend (f+64) room words
  obrto p with zero
  swap
  · obtain ⟨_,_,p⟩ := passed (cfg:=cfg) ok p
    onorm at zero p
    have h := eqCheck_ne_zero zero
    rw [acc] at h
    have eq := congrArg B256.toNat h
    rw [B256.toNat_toB256_of_lt l.acceptance.isLt] at eq
    exact ⟨Or.inl (Fin.ext eq),_,(M.read (f+64) 32).2,_,rfl,ext,frame,p⟩
  onorm at p
  exact second (prior:=prior) (cfg:=cfg) (M:=(M.read (f+64) 32).2)
    fork ok low ext frame p

theorem permit (fork : CoveredFork s.benvStat.fork)
    (ok : Good d) (low : 128 ≤ f) (room : Room M (f+96) n) (words : Frame M f l)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 l.height.val :: Nat.toB256 f :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 i :: Nat.toB256 prior.root.val :: Nat.toB256 prior.stamp.val ::
      Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G) t_056b_c4 (.done (.returned d))) :
    (Guard.allowed (permissions s b) l && Guard.within (permissions s b) l) = true ∧
    Check s b d f n l (Nat.toB256 l.height.val :: Nat.toB256 f :: Nat.toB256 i ::
      Nat.toB256 prior.root.val :: Nat.toB256 prior.stamp.val :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) := by
  have hS := fork.shanghaiOnwards
  have hi := room.high
  have auth := words.auth
  unfold mword at auth
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=36) (by decide) rfl p
  onorm at a
  rw [Nat.add_comm 32 f,auth] at a
  obtain ⟨ext,frame⟩ := extend (f+32) room words
  obtain ⟨_,_,_,_,rfl,same,left,words,yes⟩ := permitFact (height:=l.height) (key:=l.authority)
    fork low ext frame a
  ow at p
  obr p with enabled
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (returned ok p rfl).elim
  obtain ⟨either,b',m,g,same',proof⟩ := acceptance (cfg:=cfg) (prior:=prior) fork ok low left words p
  rw [sameState s same] at either
  obtain ⟨can,time⟩ := yes enabled
  refine ⟨?_,b',m,g,same'.trans same,proof⟩
  simp only [Guard.allowed,Guard.within,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨⟨can,either.imp_right And.left⟩,time,either.imp_right And.right⟩

end Blanc.Lift.FlatTransactionGuard
