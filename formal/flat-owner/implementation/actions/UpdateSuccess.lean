import FlatV.UpdateAction
import FlatV.EditProof

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {G : Nat}

theorem body (fork : CoveredFork s.benvStat.fork) (ok : Prepared s b) (gas : 7300000 ≤ G) :
    ∃ u N g, SFunc.RunExact prog s (St b (args s ++ [Nat.toB256 433,Nat.toB256 Edit.selector])
      startMem G) t_0d96_c65 (.returned (St u [Nat.toB256 Edit.selector] N (g+1))) := by
  let S := [Nat.toB256 Edit.selector]
  suffices Reaches prog s (St b (args s ++ Nat.toB256 433 :: S) startMem G)
      t_0d96_c65 (CommitDone S G 7290100) by
    obtain ⟨_,⟨u,N,g,paid,rfl⟩,run⟩ := this
    refine ⟨u,N,g-1,?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ g)]
  refine opening fork startRoom startSize ok.issuer ok.target ok.allow ok.fields
    (by decide) (by omega) ?_
  intro c m g f st cost bounds size room ptr stamp id material height
  refine grant fork st room size (by omega) (by omega) (by omega) ptr stamp id material height
    ok.issuer ok.enabled ok.target ok.fields ok.first.cap ok.grant (by decide) (by omega) ?_
  intro u n h j pr spent space lo upper al inside hi af row prior profile
  obtain ⟨_,⟨v,N,k,paid,rfl⟩,run⟩ := action (G:=h) (tag:=Nat.toB256 433) (S:=S)
    fork ok pr space lo upper al inside hi af row prior profile (by decide) (by omega)
  exact ⟨_,⟨v,N,k,by omega,rfl⟩,run⟩

/-- All three branches reach the final manager check. Deletion yields a blank
lookup. Either form of enrollment installs the authenticated key. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Edit.selector)
    (ok : Prepared s b) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Edit.Survivor s post ∧
      (if cdw s 68 = 0 then Edit.Removed s b post ∧ Edit.lookup s post 36 = blank ∧
        cdw s 324 ≠ cdw s 36 else Edit.Applied s b post ∧ Edit.Authorizations s b) ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨post,⟨run⟩,unique⟩ := entry image fresh fork value sel ok.head ok.first ok.second
    ok.limit ok.issuer.width ok.target ok.hint (by omega) fun _ _ => body fork ok (by omega)
  refine ⟨post,⟨run⟩,Edit.edit_survivor image fresh fork sel run,?_,unique⟩
  have eq : keyWord s 68 0 = cdw s 68 := rfl
  split
  · obtain ⟨removed,lookup,other,_⟩ := Edit.edit_delete image fresh fork sel (by rwa [eq]) run
    exact ⟨removed,lookup,other⟩
  · have nz : keyWord s 68 0 ≠ 0 := by rwa [eq]
    obtain ⟨_,_,_,_,_,applied⟩ := Edit.edit_path image fresh fork sel nz run
    exact ⟨applied,Edit.edit_proofs image fresh fork sel nz run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
