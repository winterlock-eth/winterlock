import FlatV.BundleVotes

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {w : Session} {bs : Bytes} {xs : List Part} {caller : Nat}
    {reached : Part → Devm → Prop}

/-- What remains to connect each concrete rowAt continuation to the
Safe observation and the live policy. Split and code checks are derived. -/
structure Remaining (w : Session) (x : Part) (before : Devm) : Prop where
  image : (w.observe x.owner).actualCode = before.getCode (Nat.toB256 x.owner).toAdr
  live : ((w.observe x.owner).rowAt (row x)).stamp ≠ 0
  approved : let r := (w.observe x.owner).rowAt (row x)
             Guard.preview w.allow w.cap r.profile r.stamp (evidence x) = some true

/-- Identify the two immutable values and Safe getter results with the
session, then supply only the remaining per-vote facts. The two results
are the hook and getter inputs to votes and all_reference. -/
theorem Parsed.finish (scan : Parsed bs caller w.tx.account.safe w.threshold w.tx.nonce
    (kec w.pin.image.data.toList) xs reached)
    (cap : w.cap ≤ 256)
    (rest : ∀ x ∈ xs, ∀ before, reached x before → Remaining w x before) :
    Hook w bs caller w.threshold (w.tx.nonce+1) xs ∧ Getters w w.threshold (w.tx.nonce+1) := by
  refine ⟨⟨cap,scan.sender,by omega,scan.parts,?_⟩,rfl,rfl,scan.noWrap⟩
  intro x hx
  obtain ⟨split,b,seen,size,pin⟩ := scan.checked x hx
  obtain ⟨image,live,approved⟩ := rest x hx b seen
  rw [Nat.add_sub_cancel]
  exact ⟨by rw [image]; exact size,by rw [image]; exact pin,split,live,approved⟩

/-- The full hook result discharges the live stamp and policy tests.
The remaining code premise relates each successful Safe call to the
nonempty image installed at hook entry, before either getter. -/
theorem Parsed.verified {initial : Devm}
    (scan : Parsed bs caller w.tx.account.safe w.threshold w.tx.nonce
      (kec w.pin.image.data.toList) xs
      (Verified initial w.allow w.cap (fun owner => (w.observe owner).rowAt)))
    (cap : w.cap ≤ 256)
    (codes : ∀ x ∈ xs, let addr := (Nat.toB256 x.owner).toAdr
      (w.observe x.owner).actualCode = initial.getCode addr ∧ (initial.getCode addr).toList ≠ []) :
    Hook w bs caller w.threshold (w.tx.nonce+1) xs ∧ Getters w w.threshold (w.tx.nonce+1) := by
  apply scan.finish cap
  intro x hx before seen
  obtain ⟨eq,nz⟩ := codes x hx
  exact ⟨eq.trans (seen.unchanged.code _ nz).symm,seen.active,seen.approved⟩

end Blanc.Lift.FlatSafeOwner.Bundle
