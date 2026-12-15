import Lake
open Lake DSL

package «system» where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib «DeviceRules» where
  srcDir := "../device"
  roots := #[`Device.OneTime]

@[default_target]
lean_lib «SysModel» where

/-- The search over every run at small sizes. -/
lean_exe «search» where
  root := `SysModel.Main
