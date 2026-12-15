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
    (era : cdw s 36 < 2^64) (row : cdw s 68 < 2^128)
    (settings : Ready s b) (stack : S.length ≤ 1) (gas : 850000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+850000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G)
        t_0bfe_c93 (.returned (St u S m g)) := by
  let input := Nat.toB256 448 :: (Reset.args s ++ tag :: S)
  have short : input.length ≤ 9 := by
    simp only [input,Reset.args,List.length_cons,List.length_append,List.length_nil]
    omega
  have frm : Room M f (128+(128+(128+(160+50000)))) :=
    ⟨room.wf,room.free,room.low,by have := room.high; omega⟩
  obtain ⟨m,g,cost,sz,rm,k,plan,copied⟩ :=
    copy (b:=b) (tag:=Nat.toB256 3088) (S:=Nat.toB256 3128 :: input) (G:=G-38)
      fork frm (by omega) hi aligned (by omega) af (by decide)
      lower limit era row (by wroom) (by omega)
  let rest := Nat.toB256 (priorValue s b) :: Nat.toB256 f :: Nat.toB256 3128 :: input
  have len : rest.length ≤ 13 := by simp only [rest,List.length_cons]; omega
  obtain ⟨m₁,g₁,cost₁,sz₁,rm₁,k₁,r₁⟩ :=
    Update.fact (b:=b) (tag:=Nat.toB256 3108) (S:=rest) (G:=g-45) (pad:=24)
      fork rm (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
      (by decide) settings.authNZ (by omega) (by omega)
  obtain ⟨m₂,g₂,cost₂,sz₂,rm₂,k₂,r₂⟩ :=
    Update.fact (b:=b) (tag:=Nat.toB256 3123) (S:=Nat.toB256 (releaseFact s b) :: rest)
      (G:=g₁-30) (pad:=24) fork rm₁ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by decide) (by decide) settings.extraNZ (by wroom) (by omega)
  have copiedPlan := plan.kept le_rfl (k₁.thenKeep k₂ (by omega))
  obtain ⟨c,m₃,g₃,cost₃,sz₃,rm₃,mgr,installed⟩ :=
    finishBegin (tag:=Nat.toB256 3128) (S:=input) (G:=g₂-12)
      fork write rm₂ sz₂ (by omega) (by omega) (by omega) copiedPlan era row settings short (by omega)
  obtain ⟨u,N,h,paid,post⟩ := finishPost (tag:=tag) (S:=S) (G:=g₃)
    fork rm₃ (by omega) (by omega) (by omega) mgr (by omega) (by omega)
  refine ⟨u,N,h,by omega,?_⟩
  rw [show G = G-38+38 by omega]
  simp only [Reset.args,List.cons_append,List.nil_append]
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 7
  rw [Catalog.endArg limit]
  refine rx_callRet rfl copied ?_
  rw [show g=g-45+45 by omega]
  unfold input
  simp only [Reset.args,List.cons_append,List.nil_append]
  owalk 4
  refine rx_mloadN (i':=480) (v:=Nat.toB256 (priorValue s b)) rfl sz (by omega) (by omega)
    ((k _ (by decide) (by omega)).trans stamp) (by wroom) ?_
  owalk 1
  refine rx_mloadN (i':=448) (v:=Nat.toB256 576) rfl sz (by omega) (by omega)
    ((k _ (by decide) (by omega)).trans ptr) (by wroom) ?_
  refine rx_mloadN (i':=576) (v:=Nat.toB256 (stored s b (cdw s 4)).id) rfl sz (by omega) (by omega)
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
