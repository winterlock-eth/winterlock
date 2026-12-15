import FlatV.ConfigModel
import FlatV.ResetModel
import FlatV.SignPrior
import FlatV.SignProof

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m t : Agile.State} {e : Agile.Env}

/-- Bound only the keys returned by live model lookups. Storage may still
hold obsolete tree data after a retirement, reset or deletion. -/
def Bounded (m : Agile.State) : Prop :=
  ∀ r k g, Agile.row m r = some (k,g) → Edit.keyHeight k.key ≤ 64

theorem Bounded.initial (p : Reconcile.Plan) : Bounded (Agile.initial p) := by
  intro r k g h
  change (Local.bootstrap p.group p.id p.verifier p.pk r.group).get r.id = some (k,g) at h
  by_cases group : r.group = p.group
  · by_cases id : r.id = p.id
    · simp [Local.bootstrap,group,id,Local.Group.put,Local.Group.get,Local.lookup] at h
      rw [← h.1]
      exact Nat.zero_le _
    simp [Local.bootstrap,group,id,Local.Group.put,Local.Group.get,Local.lookup] at h
  simp [Local.bootstrap,group,Local.Group.get,Local.lookup] at h

theorem Bounded.reset (s : Sevm) (m : Agile.State) : Bounded (Reset.next s m) :=
  Bounded.initial (Reset.plan s)

theorem Bounded.configure (h : Bounded m) (s : Sevm) : Bounded (Config.next s m) := h

theorem Bounded.retire (h : Bounded m) {g : Local.Group}
    (step : Agile.step e (domain s) m (.edit m.ledger.current.base.era
      ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) = some t) : Bounded t := by
  intro r k stamp found
  have applied := (Agile.local_step step).2
  unfold Agile.row at found
  by_cases hit : r.group = cdw s 36
  · rw [hit] at found
    have retired := Local.written applied
    simp only [request,Local.result] at retired
    rw [retired] at found
    contradiction
  rw [Local.unchanged applied hit] at found
  exact h r k stamp found

/-- Only the replacement can introduce a new height. Its bound comes
from the enrollment branch of the concrete execution. -/
private theorem replacement_height (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector) (apart : Edit.Apart s)
    (run : Exec 0 s b (.ok d)) {k : Credential} (eq : Edit.replacement s d = some k) :
    Edit.keyHeight k.key ≤ 64 := by
  unfold Edit.replacement at eq
  split at eq
  · contradiction
  rename_i nz
  cases eq
  obtain ⟨_,_,valid,_,_,post⟩ := Edit.edit_path image fresh fork sel nz run
  have height : Edit.keyHeight (Edit.installed s d).key = keyWord s 68 128 :=
    congrArg Edit.SigningKey.height (Edit.installed_signing (post.stored apart))
  rw [height]
  rcases valid.kind with ⟨_,_,bound,_⟩ | ⟨_,zero,_⟩
  · exact bound
  rw [zero]
  exact Nat.zero_le _

theorem Bounded.edit (h : Bounded m) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector) (apart : Edit.Apart s)
    (run : Exec 0 s b (.ok d)) (g : Local.Group) : Bounded (Edit.updated s d m g) := by
  intro r k stamp found
  by_cases group : r.group = (Edit.target s).group
  · simp only [Agile.row,Edit.updated,Local.commit,Edit.changeRequest,Local.result,group,↓reduceIte] at found
    by_cases id : r.id = (Edit.target s).id
    · simp only [Local.Group.get,Local.Group.put,Local.lookup,id,↓reduceIte] at found
      obtain ⟨a,replace,eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      exact replacement_height image fresh fork sel apart run replace
    rw [Local.get_other _ _ id] at found
    apply h r k stamp
    rw [Agile.row,group]
    exact found
  simp only [Agile.row,Edit.updated,Local.commit,Edit.changeRequest,ite_eq_right group] at found
  exact h r k stamp found

/-- Permission is established before using the index bound. The live
signer's represented key supplies the height required for the ABI index. -/
theorem Bounded.voter (h : Bounded m) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Sign.Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (src : ∃ v, RepAt c (words s b) m (Sign.signer s) v) : (Sign.voter s b).height ≤ 64 := by
  obtain ⟨_,rep⟩ := src
  have allowed := (Sign.signed_path image fresh fork sel run).2.2.1
  obtain ⟨k,g,found,prior,_⟩ := Sign.prior hash chain rep allowed
  exact prior.height.trans_le (h _ k g found)

end Blanc.Lift.FlatSafeOwner.All
