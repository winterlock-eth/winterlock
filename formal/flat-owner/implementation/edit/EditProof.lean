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
  obtain ⟨_,_,_,_,_,_,init,finalStorage,hs,ht,hsur,start,body⟩ := dispatch image fresh sel run
  obtain ⟨answer,_,_,install⟩ := reach fork hs ht hsur init ⟨_,start _ (by decide)⟩ body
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

/-- The survivor hint is unsigned. Every successful execution checks the
hint against the final storage, including when a manager just changed. -/
theorem edit_survivor (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) : Survivor s d := by
  obtain ⟨_,_,_,_,_,_,init,finalStorage,hs,ht,hsur,start,body⟩ := dispatch image fresh sel run
  obtain ⟨_,manager,_⟩ := reach fork hs ht hsur init ⟨_,start _ (by decide)⟩ body
  exact survivor_checked fork hsur (manager.transport finalStorage)

/-- A successful public deletion emits exactly one Written, with the
zero stamp and the six encoded calldata words. No hash premise is used. -/
theorem edit_delete_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) :
    d.logs = b.logs ++ [deletedLog s] := by
  obtain ⟨_,_,_,_,_,_,init,_,before,after,_,_,_,_,hs,ht,hsur,start,body⟩ := dispatchFull image fresh sel run
  obtain ⟨_,_,del,_⟩ := reach fork hs ht hsur init ⟨_,start _ (by decide)⟩ body
  rw [after,(del zero).2,before]

/-- No slot separation or cryptographic premise is needed to rule out
the deleted row as survivor. The guard checks the old live stamp. -/
theorem edit_delete (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) :
    Removed s b d ∧ lookup s d 36 = blank ∧ cdw s 324 ≠ cdw s 36 ∧
      (cdw s 4 ≠ cdw s 36 → (lookup s b 4).rights &&& 1 ≠ 0) := by
  obtain ⟨_,_,_,_,_,_,init,finalStorage,hs,ht,hsur,start,body⟩ := dispatch image fresh sel run
  obtain ⟨_,manager,del,_⟩ := reach fork hs ht hsur init ⟨_,start _ (by decide)⟩ body
  have removed := (del zero).1.transport finalStorage
  have bit := (survivor_checked fork hsur (manager.transport finalStorage)).1
  refine ⟨removed,removed.blank,?_,?_⟩
  · intro eq
    have same : lookup s d 324 = lookup s d 36 := by unfold lookup; rw [eq]
    rw [same,removed.blank] at bit
    cases bit
  intro other
  have allowed := edit_permission image fresh fork sel run
  simp only [Allowed,ite_eq_right other] at allowed
  exact allowed.resolve_right (fun issue => removed.occupied issue.2.1)

/-- Only the hash of the all-zero tuple needs a second-preimage premise.
A different issuer must manage even without that premise, because the
delegation branch requires an empty target. -/
theorem delete_authority (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0)
    (unique : Hk (editKeyBytes s) = Hk (List.replicate 192 0) → editKeyBytes s = List.replicate 192 0)
    (run : Exec 0 s b (.ok d)) :
    cdw s 4 ≠ cdw s 36 ∧ (lookup s b 4).rights &&& 1 ≠ 0 := by
  obtain ⟨removed,_,_,manage⟩ := edit_delete image fresh fork sel zero run
  suffices other : cdw s 4 ≠ cdw s 36 from ⟨other,manage other⟩
  intro self
  have allowed := edit_permission image fresh fork sel run
  simp only [Allowed,ite_eq_left self] at allowed
  have rights := blank_rights removed.fits (unique removed.hash)
  rw [allowed.2.1] at rights
  exact allowed.1 (by rw [rights]; rfl)

/-- The same group update and storage frame hold on both branches. -/
theorem edit_head (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (sep : Separated s b) (run : Exec 0 s b (.ok d)) : HeadEffect s b d := by
  by_cases zero : keyWord s 68 0 = 0
  · exact (edit_delete image fresh fork sel zero run).1.head sep
  exact (edit_live image fresh fork sel zero sep run).1.toHeadEffect

/-- This covers same-group siblings too. Their group write count changes,
but the epoch used for lookup is preserved. -/
theorem edit_other {z : Nat} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (sep : Separated s b) (away : Unrelated s b z)
    (run : Exec 0 s b (.ok d)) :
    lookupData (sto d s.currentTarget) z = lookupData (sto b s.currentTarget) z := by
  exact (edit_head image fresh fork sel sep run).other away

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
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Allowed s b ∧ Survivor (initSevm (child body s b g)) post ∧
      (if keyWord s 68 0 = 0 then
        Accepted (initSevm (child body s b g)) (initDevm (child body s b g)) (issuerKey s b) 0 260 ∧
        Removed s b post ∧ cdw s 324 ≠ cdw s 36
      else
        Authorizations (initSevm (child body s b g)) (initDevm (child body s b g)) ∧ Applied s b post ∧
        (Flat.Storage.credential (chainOf s) (row s post (mapSlot (cdw s 36) 3))).valid = true) := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image target fork depth fresh bound gasWord gas paid run clean size budget
  have allowed := edit_permission (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel run.some
  have same : post.getStor = raw.getStor := by
    funext a
    show (post.state.get a).stor = (raw.state.get a).stor
    rw [state]
  have survivor := edit_survivor (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel run.some
  refine ⟨post,exec,output,err,allowed,?_,?_⟩
  · have eq : sto post s.currentTarget = sto raw s.currentTarget :=
      funext (sto_of_stor (congrFun same) s.currentTarget)
    exact survivor.transport same
  split_ifs with nz
  · have grant := edit_grant (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some
    obtain ⟨⟨occ,proof,fits,hash,c,head,clear⟩,_,diff,_⟩ :=
      edit_delete (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
        rfl ⟨rfl,rfl⟩ fork sel nz run.some
    refine ⟨grant.2,Removed.transport (d := raw) ?_ same,diff⟩
    exact ⟨occ,proof,⟨fits.account,fits.first,fits.depth,fits.mask⟩,hash,c,
      ⟨head.digest,head.epoch,head.count,head.other⟩,
      ⟨clear.blank,clear.other,clear.optionsPadding,clear.tagPadding⟩⟩
  have auth := edit_proofs (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel nz run.some
  obtain ⟨installed,valid,_⟩ := edit_credential (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel nz run.some
  obtain ⟨_,_,_,_,_,applied⟩ := edit_path (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork sel nz run.some
  refine ⟨auth,?_,?_⟩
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
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_survivor
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete
#print axioms Blanc.Lift.FlatSafeOwner.Edit.delete_authority
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_head
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_other
#print axioms Blanc.Lift.FlatSafeOwner.Edit.copy
#print axioms Blanc.Lift.FlatSafeOwner.Edit.install
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_grant
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_proofs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_credential
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_rotation
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delegation
#print axioms Blanc.Lift.FlatSafeOwner.Edit.member_edit
