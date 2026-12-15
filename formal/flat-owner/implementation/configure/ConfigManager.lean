import FlatV.ConfigModel

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row}

/-- The model must cover the row being inspected and its registered
scheme, whether the configuration changes that scheme or a different one. -/
structure InspectionContext (s : Sevm) (b : Devm) (c : Codec) (e : Agile.Env) (m : Agile.State)
    (reads : Agile.Row → Scheme → Prop) (r : Agile.Row) : Prop where
  row : ∃ v, reads r v
  profile : ∀ k h, Agile.row m r = some (k,h) → reads r (scheme k.key)
  environment : ∀ i : Inspection s b r, ProfileEnvironment c e i

theorem manager (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (bound : rowId r < 2^128) (group : r.group = rowId r / 2^64)
    (rep : Rep c reads (words s b) m) (canonical : Canonical m r)
    (ctx : InspectionContext s b c e m reads r) (check : Manager s b (Nat.toB256 (rowId r))) :
    Agile.manager e m r = true ∧
    ∃ k g, Agile.row m r = some (k,g) ∧ Agile.kind (scheme k.key) = false := by
  obtain ⟨i⟩ := inspect check
  have law := read_law fork hash bound group (profile_law fork hash (ctx.environment i))
  obtain ⟨k,_,facts⟩ := manager_facts i law
  obtain ⟨v,read⟩ := ctx.row
  obtain ⟨g,found,_⟩ := live_registration (rep _ v read) facts.found
  have src := rep _ _ (ctx.profile k g found)
  have enabled := src.catalog.symm.trans facts.enabled
  exact ⟨manager_of_row canonical found facts.right enabled (facts.present (src.kindOf enabled)),
    k,g,found,(canonical k g found facts.right).2⟩

end Blanc.Lift.FlatSafeOwner.Config
