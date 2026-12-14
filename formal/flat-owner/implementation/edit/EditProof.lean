import FlatV.EditAuthorization
import FlatV.EditLive

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- All internal memory bounds follow from the fresh frame. The verifier
witnesses use the original storage and the slices decoded from this call. -/
theorem edit_path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    ∃ checked, checked.getStor = b.getStor ∧ ValidEnrollment s checked 68 ∧
      Answer s b (issuerKey s b) 0 260 ∧ Possession s b ∧ Applied s b d := by
  obtain ⟨_,_,_,_,_,_,init,finalStorage,hs,ht,_,start,body⟩ := dispatch image fresh sel run
  obtain ⟨answer,install⟩ := reach fork hs ht init ⟨_,start _ (by decide)⟩ body
  obtain ⟨checked,same,v,pos,post⟩ := install nz
  exact ⟨checked,same,v,answer,pos,post.transport finalStorage⟩

/-- The non-deletion path writes a nonzero registration over the updated
group head, using the issuer's pre-edit stamp even for a self-rotation. -/
theorem edit_live (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    LiveEdit s b d ∧ (lookup s d 36).stamp ≠ 0 := by
  obtain ⟨_,_,_,_,_,applied⟩ := edit_path image fresh fork sel nz run
  have result := applied.live sep
  exact ⟨result,result.nonzero⟩

/-- This covers same-group siblings too. Their group write count changes,
but the epoch used for lookup is preserved. -/
theorem edit_other {z : Nat} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (away : Unrelated s b z)
    (run : Exec 0 s b (.ok d)) :
    lookupData (sto d s.currentTarget) z = lookupData (sto b s.currentTarget) z := by
  obtain ⟨_,_,_,_,_,applied⟩ := edit_path image fresh fork sel nz run
  exact applied.other sep away

def Authorizations (s : Sevm) (b : Devm) : Prop :=
  CurrentIssuer s b ∧ Accepted s b (issuerKey s b) 0 260 ∧
  if oneTimeByte s b (keyWord s 68 0) = 0 then
    Accepted s b (proposedKey s) 1 292
  else sliceLen s 292 = 0

/-- Which proof slices received a positive response depends on the
registered one-time flag, read from storage at entry. -/
theorem edit_proofs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    Authorizations s b := by
  obtain ⟨_,same,v,grantAnswer,pos,_⟩ := edit_path image fresh fork sel nz run
  refine ⟨(edit_permission image fresh fork sel run).current,grantAnswer.accepted fork,?_⟩
  have kind := v.kind
  unfold oneTimeByte
  unfold EnrollmentKind oneTimeByte at kind
  rw [sto_of_stor (congrFun same)] at kind
  rcases kind with ⟨oneTime,positive,_⟩ | ⟨reusable,zero,_⟩
  · rw [ite_eq_right oneTime]
    exact (pos.resolve_left (fun h => positive.ne' h.1)).2
  rw [ite_eq_left reusable]
  have answer := (pos.resolve_right (fun h => h.1 zero)).2
  exact answer.accepted fork

/-- Profile classification uses the initial storage. The decoded fields
refer to the final target row, independently of its previous contents. -/
theorem edit_credential (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    let slot := mapSlot (cdw s 36) 3
    let k := Flat.Storage.credential (chainOf s) (row s d slot)
    Stored s d slot 68 ∧ k.valid = true ∧
    Agile.kind (scheme k.key) = decide (oneTimeByte s b (keyWord s 68 0) ≠ 0) ∧
    (k.rights.manage = true → k.rights.scope = .all ∧ Agile.kind (scheme k.key) = false) := by
  obtain ⟨_,same,v,_,_,post⟩ := edit_path image fresh fork sel nz run
  have post := post.stored
  have facts := v.credential_facts (chainOf s) post.account post.depth post.mask
  unfold oneTimeByte at facts
  rw [sto_of_stor (congrFun same)] at facts
  exact ⟨post,facts⟩

/-- A successful self-replacement, even by a manager, preserves the
permission mask and scope in storage and requires the ROTATE bit. -/
theorem edit_rotation (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (self : cdw s 4 = cdw s 36) (run : Exec 0 s b (.ok d)) :
    let old := lookup s b 4
    let final := row s d (mapSlot (cdw s 36) 3)
    old.rights &&& 2 ≠ 0 ∧ Flat.Storage.rights.read final = old.rights ∧ scope.read final = old.scope := by
  have ok := edit_permission image fresh fork sel run
  simp only [Allowed,ite_eq_left self] at ok
  obtain ⟨post,_⟩ := edit_credential image fresh fork sel nz run
  exact ⟨ok.1,post.mask.trans ok.2.1,post.account.trans ok.2.2⟩

/-- A non-manager installing another row can only issue a transaction
tree for one account in its own group. -/
theorem edit_delegation (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (other : cdw s 4 ≠ cdw s 36)
    (limited : (lookup s b 4).rights &&& 1 = 0) (run : Exec 0 s b (.ok d)) :
    let issuer := lookup s b 4
    let final := row s d (mapSlot (cdw s 36) 3)
    cdw s 4 / 2^64 = cdw s 36 / 2^64 ∧ (lookup s b 36).stamp = 0 ∧ issuer.rights &&& 12 = 12 ∧
    0 < height.read final ∧ height.read final ≤ 64 ∧ Flat.Storage.rights.read final = 8 ∧
    scope.read final ≠ 0 ∧ (issuer.scope = 0 ∨ scope.read final = issuer.scope) ∧
    oneTimeByte s b (profile.read final) ≠ 0 ∧ sliceLen s 292 = 0 := by
  have ok := edit_permission image fresh fork sel run
  simp only [Allowed,ite_eq_right other] at ok
  obtain ⟨group,empty,tree,tx,scopeOk⟩ := ok.resolve_left (fun h => h limited)
  obtain ⟨_,same,v,_,pos,post⟩ := edit_path image fresh fork sel nz run
  have post := post.stored
  have noProof := (pos.resolve_left (fun h => tree h.1)).2
  rcases v.kind with ⟨byte,lo,hi,mask,addr,_⟩ | ⟨_,zero,_⟩
  · unfold oneTimeByte at byte
    rw [sto_of_stor (congrFun same)] at byte
    dsimp only
    rw [post.depth,post.mask,post.account,post.id]
    exact ⟨group,empty,tx,lo,hi,mask,addr.ne',scopeOk,byte,noProof⟩
  exact (tree zero).elim

open FlatProxy
open OwnerEvm.Proxy (Runs)

/-- Specialize to a clean delegated run of the pinned implementation.
Both the permission lookup and the final row use the member's storage. -/
theorem member_edit {raw : Devm} {g : Nat}
    (image : s.code = FlatProxy.runtime) (target : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector) (nz : keyWord s 68 0 ≠ 0)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Allowed s b ∧ Authorizations (initSevm (child body s b g)) (initDevm (child body s b g)) ∧
      Applied s b post ∧
      (Flat.Storage.credential (chainOf s) (row s post (mapSlot (cdw s 36) 3))).valid = true := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image target fork depth fresh bound gasWord gas paid run clean size budget
  have allowed := edit_permission (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel run.some
  have auth := edit_proofs (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel nz run.some
  obtain ⟨installed,valid,_⟩ := edit_credential (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel nz run.some
  obtain ⟨_,_,_,_,_,applied⟩ := edit_path (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel nz run.some
  have same : post.getStor = raw.getStor := by
    funext a
    show (post.state.get a).stor = (raw.state.get a).stor
    rw [state]
  refine ⟨post,exec,output,err,allowed,auth,?_,?_⟩
  · obtain ⟨grantFact,extra,c,head,nzStamp,written⟩ := applied
    apply Applied.transport (d := raw) _ same
    exact ⟨grantFact,extra,c,⟨head.digest,head.epoch,head.count,head.other⟩,nzStamp,
      ⟨⟨installed.id,installed.material,installed.account,installed.first,installed.depth,installed.mask⟩,
       written.stamp,written.era,written.epoch,written.other⟩⟩
  · have eq : row s post (mapSlot (cdw s 36) 3) = row s raw (mapSlot (cdw s 36) 3) := by
      funext i
      exact sto_of_stor (congrFun same) _ _
    rw [eq]
    exact valid

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_permission
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_path
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_live
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_other
#print axioms Blanc.Lift.FlatSafeOwner.Edit.copy
#print axioms Blanc.Lift.FlatSafeOwner.Edit.install
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_grant
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_proofs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_credential
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_rotation
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delegation
#print axioms Blanc.Lift.FlatSafeOwner.Edit.member_edit
