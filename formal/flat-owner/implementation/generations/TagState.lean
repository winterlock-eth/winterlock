import FlatV.Layout

namespace Blanc.Lift.FlatSafeOwner
open Flat Flat.Storage Flat.Policy
set_option autoImplicit false

/-- A stale row cannot carry a tag from a later book or from a future
epoch in its present book. Profile admissions obey the same era bound.
Eras are read with `eraOf` (a raw `_era` of zero is era one). -/
structure Tags (c : Codec) (w : Flat.Storage.Words) (r : Agile.Row) (v : Scheme) : Prop where
  row : rowEra.read (rowWords c w r) ≤ eraOf w
  epoch : rowEra.read (rowWords c w r) = eraOf w →
    rowEpoch.read (rowWords c w r) ≤ headEpoch.read (groupWords c w r.group)
  admission : statusAdmitted.read (statusWords c w (Agile.ident v)) ≤ eraOf w

theorem Tags.transport {c c' : Codec} {w : Flat.Storage.Words} {r : Agile.Row} {v : Scheme}
    (tags : Tags c w r v) (eq : c'.slot = c.slot) : Tags c' w r v := by
  obtain ⟨row,epoch,admission⟩ := tags
  constructor <;> simp only [rowWords,groupWords,statusWords,eq] at * <;> assumption

end Blanc.Lift.FlatSafeOwner
