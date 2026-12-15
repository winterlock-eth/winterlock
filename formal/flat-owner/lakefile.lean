import Lake
open Lake DSL

package «flat-owner» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Flat

/-- Reuse the two core-only device specifications directly, without the Aeneas project. -/
lean_lib Device where
  srcDir := "../device"
  roots := #[`Device.OneTime, `Device.Stateless]
