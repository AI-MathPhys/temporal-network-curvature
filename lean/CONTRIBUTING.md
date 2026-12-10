# Contributing

## Environment and build

Install [Elan](https://github.com/leanprover/elan), then run:

```bash
lake update
lake exe cache get
lake build --wfail
python3 scripts/check_lean_placeholders.py
python3 scripts/check_statement_coverage.py
lake env lean Audit/AxiomAudit.lean
```

The version in `lean-toolchain` is authoritative. Do not update Lean or mathlib
without updating the manifest and documenting the migration.

## Lean conventions

- Use descriptive `snake_case` theorem names in the `Renewal` namespace.
- Keep imports narrow and add module documentation for new public modules.
- Do not add `sorry`, `admit`, tactic suggestion placeholders, `unsafe`, or
  custom axioms.
- Do not turn a proof obligation into a theorem parameter or interface field.
- Analytic interfaces are permitted only for genuinely unbuilt infrastructure;
  downstream statements must be classified as `conditional_interface`.
- Add every public paper statement to both ledgers by running
  `python3 scripts/sync_statement_ledger.py`, then validate coverage.
- Add each new headline theorem or interface projection to
  `Audit/AxiomAudit.lean`.

Pull requests must pass the placeholder scan, ledger validation, warning-free
Lean build, `leanchecker`, `nanoda`, axiom audit, and documentation build.

