import FlatV.GuardReference

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false

/-- Replay the journal a second time, reading the predictable stamp of each
child from the first pass. The only other input per installation is its height.
The parent always names the issuing registration, even across a reset. -/
def replayRoots (s : Sevm) (plans : Nat → Nat) (heads : Stamp.Heads)
    (j : External.Journal) (heights : Heights) : Stamp.Table :=
  let stamps := Stamp.replay (Edit.mix s plans) heads j
  Stamp.replay (fun prior i => date prior (stamps (some i.child)) (heights i.child)) heads j

/-- One observed root can be compared to one journal cell. No premise
about all possible openings, link order or distinct block heights is needed. -/
theorem replay_chain {s : Sevm} {plans : Nat → Nat} {heads : Stamp.Heads}
    {j : External.Journal} {heights : Heights} {d : Agile.Domain} {p : Reconcile.Plan}
    {m : Agile.State} {ref : Option External.Ref} {xs : Stamp.Opening}
    (run : External.History d p m j) (chain : Stamp.Chain j heads ref xs) :
    replayRoots s plans heads j heights ref = (digest (xs.map (link s plans heights))).root := by
  let stamps := Stamp.replay (Edit.mix s plans) heads j
  let mix : Stamp.Mix := fun prior i => date prior (stamps (some i.child)) (heights i.child)
  have correct := Stamp.consistent mix heads run
  induction chain with
  | start => exact correct.1
  | @next l prior mem tail ih =>
    have full := Stamp.Chain.next mem tail
    have stampEq := (Stamp.stored (Stamp.consistent (Edit.mix s plans) heads run) full).trans
      (digest_eq (s := s) (plans := plans) (heights := heights) (shapes run full)).symm
    change Stamp.replay mix heads j (some l.child) = _
    rw [correct.2 l mem]
    change date (replayRoots s plans heads j heights l.parent)
      (Stamp.replay (Edit.mix s plans) heads j (some l.child)) (heights l.child) = _
    rw [ih,stampEq]
    rfl

end Blanc.Lift.FlatSafeOwner.Guard
