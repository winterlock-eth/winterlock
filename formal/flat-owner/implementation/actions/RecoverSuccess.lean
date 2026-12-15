import FlatV.RecoverSuccessInputs
import FlatV.RecoverFinish
import FlatV.ResetProof

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {G : Nat}

theorem body (fork : CoveredFork s.benvStat.fork) (ok : Prepared s b) (gas : 7400001 ≤ G) :
    ∃ u N g, SFunc.RunExact prog s (St b (Reset.args s ++ [Nat.toB256 433,Nat.toB256 Reset.selector])
      startMem G) t_0aad_c71 (.returned (St u [Nat.toB256 Reset.selector] N (g+1))) := by
  let S := [Nat.toB256 Reset.selector]
  let done := fun o => ∃ (u : Devm) (N : Mem) (g : Nat), o = Outcome.returned (St u S N (g+1))
  suffices Reaches prog s (St b (Reset.args s ++ Nat.toB256 433 :: S) startMem G)
      t_0aad_c71 done by
    obtain ⟨_,⟨u,N,g,rfl⟩,run⟩ := this
    exact ⟨u,N,g,run⟩
  refine approvals fork ok (by decide) (by omega) ?_
  intro c m g j kept paid room low upper aligned before high af ptr stamp id
  have lower := ok.second.1
  have row : stored s c (cdw s 4) = stored s b (cdw s 4) := by
    unfold stored
    rw [kept.words_eq]
  obtain ⟨u,N,h,cost,run⟩ := finish (b:=c) (S:=S) (tag:=Nat.toB256 433) (G:=g)
    fork ok.write room low upper high aligned af before ptr
    (by rw [row]; exact stamp) (by rw [row]; exact id) (by omega)
    ok.limit ok.issuer.width ok.era ok.row (ok.install.preserved kept) (by decide) (by omega)
  refine ⟨_,⟨u,N,h-1,?_⟩,run⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]

/-- A reset has one successful result from PC zero given well-formed
calldata, current storage, sufficient gas and both verifier answers.
The inverse execution proof recovers the installed key and manager check. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Reset.selector)
    (ok : Prepared s b) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Reset.Authorized s b ∧
      Reset.releaseFact s b ≠ 0 ∧ Reset.acceptFact s ≠ 0 ∧ Reset.Applied s b post ∧
      Manager s post (Nat.toB256 (cdw s 68)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨post,⟨run⟩,unique⟩ := entry image fresh fork value sel ok.first ok.second ok.limit
    ok.issuer.width (by omega) fun _ _ => body fork ok (by omega)
  obtain ⟨auth,rel,acc,installed,mgr⟩ := Reset.reset image fresh fork sel run
  exact ⟨post,⟨run⟩,auth,rel,acc,installed,mgr,unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
