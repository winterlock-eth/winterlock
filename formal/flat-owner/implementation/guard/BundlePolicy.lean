import FlatV.BundleVotes
import FlatV.GuardReplay

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- All premises about the desired account filter and registration history
are separate from the Safe projection and the hook's byte-level checks. -/
inductive Mode (w : Session) (x : Part) (o : Observation) (r : External.Report)
    (filter : Agile.Filter) : Prop where
  | current (cap : w.cap = 0) (mode : filter.mode = .current)
  | history {limit : Nat} {p : Reconcile.Plan} {j : External.Journal}
      {plans : Nat → Nat} {heads : Stamp.Heads} {heights : Guard.Heights}
      (positive : 0 < w.cap) (run : External.History (domain w x) p o.model j)
      (mode : filter.mode = .history limit) (budget : 2*w.cap ≤ limit)
      (past : ∀ path, o.model.ledger.paths (approval o).group (approval o).q.id = some path →
        ∀ f ∈ path, Guard.Agrees w.allow filter f)
      (stored : o.codec.stamp o.model.ledger (Sign.signer o.s) (group o) =
        (Stamp.replay (Edit.mix o.s plans) heads j (some r.atRow)).val)
      (dated : words o.s o.before (mapSlot (row x) 7) =
        (Guard.replayRoots o.s plans heads j heights (some r.atRow)).val)
      (safe : ∀ xs, Stamp.Chain j heads (some r.atRow) xs →
        Guard.Safe (xs.map (Guard.link o.s plans heights)) w.cap (evidence x))

def PolicyFor (pol : Agile.Policies) (w : Session) (x : Part) (o : Observation) :=
  ∀ r, report w x o = some r → ∃ filter, pol r.account = some filter ∧
    Guard.Agrees w.allow filter (.transaction,r.profile) ∧ Mode w x o r filter

variable {w : Session} {o : Observation} {x : Part} {pol : Agile.Policies}
    {bs : Bytes} {xs : List Part} {caller threshold observed : Nat}

theorem Counted.reference (ok : Counted w x o) (auth : PolicyFor pol w x o) :
    External.reference pol .sequential o.env (domain w x) o.model
      (demand w w.tx) (approval o) = true := by
  obtain ⟨r,live,tx,id⟩ := ok.inspected
  obtain ⟨filter,policy,today,mode⟩ := auth r live
  have yes := ok.approved
  unfold report at live
  cases mode with
  | current cap mode =>
    rw [cap] at yes
    exact (Guard.current_reference live tx id policy mode today yes).2
  | history positive run mode budget past stored dated safe =>
    exact (Guard.history_reference positive run live tx id policy mode budget today past
      (Fin.ext (ok.stamp.trans stored)) (fun _ chain =>
        (Fin.ext (ok.root.trans dated)).trans (Guard.replay_chain run chain)) safe yes).1

theorem all_reference (safe : Accepted w bs) (hook : Hook w bs caller threshold observed xs)
    (getters : Getters w threshold observed)
    (unchanged : ∀ x ∈ xs, Stable w (w.observe x.owner))
    (auth : ∀ x ∈ xs, PolicyFor pol w x (w.observe x.owner)) :
    Safe.check (rules w) w.tx (xs.map (vote w)) = true ∧
    ∀ x ∈ xs, let o := w.observe x.owner
      External.reference pol .sequential o.env (domain w x) o.model
        (demand w w.tx) (approval o) = true := by
  obtain ⟨_,_,_,valid,_,checked⟩ := votes safe hook getters unchanged
  exact ⟨valid,fun x hx => (checked x hx).reference (auth x hx)⟩

end Blanc.Lift.FlatSafeOwner.Bundle
