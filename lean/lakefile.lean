import Lake
open Lake DSL

package «renewal-formalization» where
  version := v!"0.1.0"
  description := "Lean 4 formalization of hazard-preserving renewal dynamics"
  keywords := #["renewal-processes", "hypergraphs", "probability", "formalization"]
  license := "MIT"
  reservoir := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib Renewal where
  roots := #[`Renewal]
