import FlatV.AllRetire
import FlatV.EditBridge
import FlatV.ConfigModel
import FlatV.ResetModel
import FlatV.SignPrior
import FlatV.SignProof

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m t : Agile.State} {e : Deadline.Env}

/-- Bound only the keys returned by live model lookups. Storage may still
hold obsolete tree data after a retirement, reset or deletion. -/
def Bounded (m : Agile.State) : Prop :=
  ∀ r k g, Agile.row m r = some (k,g) → Edit.keyHeight k.key ≤ 64

/-- The signature proof's local copy of the key height is edit's. -/
theorem keyHeight_sign (k : Key) : Sign.keyHeight k = Edit.keyHeight k := by
  cases k <;> rfl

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

theorem Bounded.configure (h : Bounded m) (s : Sevm) (g : Local.Group) : Bounded (Config.next s m g) := h

theorem Bounded.retire (h : Bounded m) {g : Local.Group} {now : Nat}
    (step : Deadline.step e (domain s) now m (action s m g) (witness s) = some t) : Bounded t := by
  intro r k stamp found
  have applied := (Agile.local_step (Deadline.lands step).2).2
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
from the enrollment branch of the concrete execution (`_valid`). -/
theorem Bounded.edit (h : Bounded m) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector) (sep : Edit.Separated s b)
    (run : Exec 0 s b (.ok d)) (g : Local.Group) : Bounded (Edit.updated s d m g) := by
  intro r k stamp found
  by_cases hit : r = Edit.target s
  · subst hit
    rw [Edit.updated_target] at found
    obtain ⟨a,replace,eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact Edit.replacement_height image fresh fork sel sep run replace
  rw [Edit.updated_other hit] at found
  exact h r k stamp found

/-- Permission is established before using the index bound. The live
signer's represented key supplies the height required for the ABI index. -/
theorem Bounded.voter (h : Bounded m) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Sign.Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (src : ∃ v, RepAt c (words s b) m (Sign.signer s) v) : (Sign.voter s b).height ≤ 64 := by
  obtain ⟨_,rep⟩ := src
  obtain ⟨env,_,allowed,_⟩ := Sign.signed_path image fresh fork sel run
  obtain ⟨k,g,found,prior,_⟩ := Sign.prior hash chain genesis env.row rep allowed
  exact (prior.height.trans (keyHeight_sign k.key)).trans_le (h _ k g found)

end Blanc.Lift.FlatSafeOwner.All
