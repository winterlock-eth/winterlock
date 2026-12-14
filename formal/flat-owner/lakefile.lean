import Lake
open Lake DSL

package «flat-owner» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Flat

/-- Reuse the two core-only device specifications directly, without the Aeneas project. -/
lean_lib Device where
  srcDir := "../device"
  roots := #[`Device.OneTime, `Device.Spec]

/-- The current three-slot AdminOwner specification, independent of the flat experiment. -/
lean_lib Owner where
  srcDir := "../owner"
  roots := #[`Owner.Model, `Owner.Props]
