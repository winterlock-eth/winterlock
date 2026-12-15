import Lake
open Lake DSL

/-! Shared EVM lemmas for the flat owner and its verifier adapters. -/

package «owner-evm»

require blanc from git
  "https://github.com/skbaek/blanc.git" @ "251128de090c5b14c655d9be5dfbc7dd35076a92"

@[default_target]
lean_lib «OwnerEvm» where
  leanOptions := #[⟨`autoImplicit, false⟩]
