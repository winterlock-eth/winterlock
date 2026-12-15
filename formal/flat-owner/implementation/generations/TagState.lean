import FlatV.AllInvariant

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

/-- A stale row cannot carry a tag from a later book or from a future
epoch in its present book. Profile admissions obey the same era bound. -/
structure Tags (c : Codec) (w : Flat.Storage.Words) (r : Agile.Row) (v : Scheme) : Prop where
  row : rowEra.read (rowWords c w r) ≤ era.read w
  epoch : rowEra.read (rowWords c w r) = era.read w →
    rowEpoch.read (rowWords c w r) ≤ headEpoch.read (groupWords c w r.group)
  admission : w (c.slot (Agile.ident v) 5) % 2^64 ≤ era.read w

end Blanc.Lift.FlatSafeOwner
