import Lake
open Lake DSL

package «temporal-network-curvature» where
  version := v!"1.0.0"
  description := "Lean 4 formalization of 'A curvature principle governs spreading in temporal networks'"
  keywords := #["temporal-networks", "curvature-principle", "spreading", "probability", "formalization"]
  license := "MIT"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib Curvature where
  roots := #[`Curvature]
