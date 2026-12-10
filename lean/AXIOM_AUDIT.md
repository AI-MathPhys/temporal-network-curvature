# Axiom audit

[`Audit/AxiomAudit.lean`](Audit/AxiomAudit.lean) imports only the public root
module and runs `#print axioms` on representative declarations from every
implemented proof layer. Run it with:

```bash
lake env lean Audit/AxiomAudit.lean
```

Interpretation:

- `propext`, `Classical.choice`, and `Quot.sound` are standard parts of Lean's
  trusted logical environment and mathlib's classical development style.
- `sorryAx` indicates an incomplete proof and is prohibited. CI fails if it is
  present in the audit output.
- Every custom project axiom is prohibited. The source audit rejects any
  project-owned `axiom` declaration.
- A theorem parameter or typeclass instance is not a global axiom. In
  particular, declarations under `Renewal.Interfaces` expose conditional
  analytic infrastructure through explicit instance parameters. Compilation
  and `#print axioms` do not prove that an instance exists.
- `Renewal.Certificates.k2_barrier_bracket` checks the implication from a
  `BarrierCertificate`; the current repository does not kernel-check the
  external interval-arithmetic trace that would construct that certificate.

`#print axioms` audits global dependencies but cannot by itself identify an
overly powerful theorem parameter. The statement ledger and manual signature
review provide that complementary audit.
