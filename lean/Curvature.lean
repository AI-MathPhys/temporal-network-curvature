import Curvature.Response.Threshold
import Curvature.Response.Regret
import Curvature.Reach.Transmission
import Curvature.Reach.Uncertainty
import Curvature.ObservationContraction
import Curvature.DomainExtensions

/-!
# A curvature principle governs spreading in temporal networks

Import this module for the complete library. For a smaller dependency graph
import the specific module listed in the statement map in `lean/README.md`.

* `Response` develops the common spectral comparison used in Parts A and H.
* `Reach` builds exact transmissions, path bounds and decision intervals
  for Part C from one schedule and one independent contact law.
* `ObservationContraction` proves Part E from coordinate integrability.
* `MathlibExt` contains the probability, calculus and interval lemmas.
* `DomainExtensions` collects further examples and independent identities.
-/
