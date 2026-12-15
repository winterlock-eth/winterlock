import FlatV.RecoverFinishBegin
import FlatV.RecoverFinishPost
import FlatV.RecoverCopy
import FlatV.UpdateFact
import FlatV.CatalogBeginArg

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256}

private theorem loadRoot {n : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (signer : cdw s 4 < 2^128) (space : Room M (f+128) n)
    (sz : M.size=f+128+24) (af : (f+24)%32=0)
    (stack : S.length ≤ 1) (gas : 2500 ≤ G)
    (tail : ∀ (c : Devm) (m : Mem) g, c.state = b.state → m.size=M.size → Room m (f+128) n →
      Keeps M m (f+128) → G ≤ g+2500 →
      Reaches prog s (St c (Nat.toB256 (Reset.priorRoot s c) :: Nat.toB256 32 ::
        Nat.toB256 f :: Nat.toB256 3304 :: Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g)
        (tailAt 18 t_0c9d_c94) P) :
    Reaches prog s (St b (Nat.toB256 f :: Nat.toB256 3304 ::
      Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G) t_0c9d_c94 P := by
  have push := fork.rules_push0
  have lo : 96 ≤ M.size := by omega
  have aligned : M.size%32=0 := by omega
  simp only [Reset.args,List.cons_append,List.nil_append]
  fpay 150
  fwalk 7
  onorm
  rw [and128,Nat.mod_eq_of_lt signer]
  scratch0 aligned, lo
  fwalk 4
  scratch32 aligned, lo
  fwalk 3
  scratchK aligned, lo, cdw s 4, 7
  refine Reaches.sload fork (by omega) (by wroom) fun h _ _ => ?_
  obtain ⟨len,sp,keep⟩ := scratchFrame (u:=Nat.toB256 (cdw s 4)) (v:=Nat.toB256 7) space lo
  have ready := tail _ _ h (loadedState s b (Nat.toB256 (mapSlot (cdw s 4) 7))) len sp keep (by omega)
  simp only [Reset.priorRoot,words,sto_afterSload,getStorVal_eq_sto] at ready ⊢
  exact ready

/-- From successful acceptance to a completed reset. Both nonzero facts,
the era change, re-admission, installation, and final manager probe run
within this budget. -/
theorem finish (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f 100000) (lo : f ≤ M.size) (hi : M.size ≤ f+63) (high : f ≤ 76000)
    (aligned : M.size%32=0) (af : (f+24)%32=0) (outside : 768 ≤ f)
    (ptr : mword M 448 = Nat.toB256 576)
    (stamp : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (lower : 164 ≤ s.data.length) (limit : s.data.length < 2^64)
    (signer : cdw s 4 < 2^128) (era : cdw s 36 < 2^64) (row : cdw s 68 < 2^128)
    (settings : Ready s b) (stack : S.length ≤ 1) (gas : 850000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+850000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G)
        t_0c8b_c94 (.returned (St u S m g)) := by
  let input := Nat.toB256 448 :: (Reset.args s ++ tag :: S)
  have short : input.length ≤ 9 := by
    simp only [input,Reset.args,List.length_cons,List.length_append,List.length_nil]
    omega
  have frm : Room M f (128+(128+(128+(160+50000)))) :=
    ⟨room.wf,room.free,room.low,by have := room.high; omega⟩
  obtain ⟨m,g,cost,sz,rm,k,plan,copied⟩ :=
    copy (b:=b) (tag:=Nat.toB256 3229) (S:=Nat.toB256 3304 :: input) (G:=G-38)
      fork frm (by omega) hi aligned (by omega) af (by decide)
      lower limit era row (by wroom) (by omega)
  let done := fun o => ∃ (u : Devm) (N : Mem) (h : Nat),
    G ≤ h+850000 ∧ o = Outcome.returned (St u S N h)
  suffices Reaches prog s (St b input M G) t_0c8b_c94 done by
    obtain ⟨_,⟨u,N,h,paid,rfl⟩,run⟩ := this
    exact ⟨u,N,h,paid,run⟩
  refine Reaches.back (X:=St b (Nat.toB256 f :: Nat.toB256 3304 :: input) m g)
    (g:=t_0c9d_c94) ?_ ?_
  · intro o run
    rw [show G = G-38+38 by omega]
    unfold input
    simp only [Reset.args,List.cons_append,List.nil_append]
    owalk 3
    refine rx_calldatasize (by wroom) ?_
    owalk 7
    rw [Catalog.endArg limit]
    exact rx_callRet rfl copied run
  refine loadRoot fork signer rm sz af stack (by omega) ?_
  intro c m' g' same len space keep spent
  have pr : Preserves b c := Preserves.before (u:=c) ⟨fun _ => rfl,fun _ _ => rfl⟩ same
  have data : stored s c (cdw s 4) = stored s b (cdw s 4) := by
    unfold stored; rw [pr.words_eq]
  rw [← data] at stamp id
  have settings := settings.preserved pr
  have sz := len.trans sz
  have plan := plan.kept le_rfl keep
  have k := k.thenKeep keep (by omega)
  let rest := Nat.toB256 (priorValue s c) :: Nat.toB256 (Reset.priorRoot s c) ::
    Nat.toB256 f :: Nat.toB256 3304 :: input
  have len : rest.length ≤ 13 := by simp only [rest,List.length_cons]; omega
  obtain ⟨m₁,g₁,cost₁,sz₁,rm₁,k₁,r₁⟩ :=
    Update.fact (b:=c) (tag:=Nat.toB256 3284) (S:=rest) (G:=g'-44) (pad:=24)
      fork space (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
      (by decide) settings.authNZ (by omega) (by omega)
  obtain ⟨m₂,g₂,cost₂,sz₂,rm₂,k₂,r₂⟩ :=
    Update.fact (b:=c) (tag:=Nat.toB256 3299) (S:=Nat.toB256 (releaseFact s c) :: rest)
      (G:=g₁-30) (pad:=24) fork rm₁ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by decide) (by decide) settings.extraNZ (by wroom) (by omega)
  have copiedPlan := plan.kept le_rfl (k₁.thenKeep k₂ (by omega))
  obtain ⟨v,m₃,g₃,cost₃,sz₃,rm₃,mgr,installed⟩ :=
    finishBegin (tag:=Nat.toB256 3304) (S:=input) (G:=g₂-12)
      fork write rm₂ sz₂ (by omega) (by omega) (by omega) copiedPlan era row settings short (by omega)
  obtain ⟨u,N,h,paid,post⟩ := finishPost (tag:=tag) (S:=S) (G:=g₃)
    fork rm₃ (by omega) (by omega) (by omega) mgr (by omega) (by omega)
  refine ⟨_,⟨u,N,h,by omega,rfl⟩,?_⟩
  rw [show g'=g'-44+44 by omega]
  simp only [Reset.args,List.cons_append,List.nil_append]
  owalk 3
  refine rx_mloadN (i':=480) (v:=Nat.toB256 (priorValue s c)) rfl sz (by omega) (by omega)
    ((k _ (by decide) (by omega)).trans stamp) (by wroom) ?_
  owalk 1
  refine rx_mloadN (i':=448) (v:=Nat.toB256 576) rfl sz (by omega) (by omega)
    ((k _ (by decide) (by omega)).trans ptr) (by wroom) ?_
  refine rx_mloadN (i':=576) (v:=Nat.toB256 (stored s c (cdw s 4)).id) rfl sz (by omega) (by omega)
    ((k _ (by decide) (by omega)).trans id) (by wroom) ?_
  owalk 5
  refine rx_callRet rfl r₁ ?_
  rw [show g₁=g₁-30+30 by omega]
  unfold rest input
  simp only [Reset.args,List.cons_append,List.nil_append]
  owalk 8
  rw [show Bytes.toB256 [64]+Nat.toB256 36=Nat.toB256 100 from rfl, dataWord_eq s 100,
    Nat.mod_eq_of_lt (by decide : 100<2^256)]
  refine rx_callRet rfl r₂ ?_
  rw [show g₂=g₂-12+12 by omega]
  owalk 2
  exact rx_callRet rfl installed post

end Blanc.Lift.FlatSafeOwner.Live.Recover
