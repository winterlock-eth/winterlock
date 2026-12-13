import Lake
open Lake DSL

package recovery where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «system» from "../system"

lean_lib BudgetRules where
  srcDir := "../device/Device"
  roots := #[`Stateless]

@[default_target]
lean_lib Recovery
