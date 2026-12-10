import Lake
open Lake DSL

package «renewal-formalization» where
  version := v!"0.2.0"
  description := "Lean 4 formalization of the curvature principle for temporal networks and companion renewal foundations"
  keywords := #["temporal-networks", "curvature-principle", "renewal-processes", "probability", "formalization"]
  license := "MIT"
  reservoir := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib Curvature where
  roots := #[`Curvature]

@[default_target]
lean_lib Renewal where
  roots := #[`Renewal]
