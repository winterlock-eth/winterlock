import Lake
open Lake DSL

/-! Core Lean models of one-time key reservations, concurrent requests and storage failures. -/

package «keylog» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «Keylog» where
