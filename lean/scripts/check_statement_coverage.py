#!/usr/bin/env python3
"""Validate required statement-ledger fields and CSV/JSON consistency."""

from __future__ import annotations

import csv
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CSV_PATH = ROOT / "Artifacts" / "statement_status.csv"
JSON_PATH = ROOT / "Artifacts" / "supplement_statement_ledger.json"
REQUIRED = {"kind", "title", "source_label", "source_line", "status",
            "lean_identifier", "module", "dependencies", "notes",
            "certificate_artifacts"}
VALID = {"proved", "conditional_interface", "computer_certified",
         "statement_encoded", "not_started"}


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def lean_identifiers() -> set[str]:
    declarations: set[str] = set()
    namespace = ""
    pattern = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|class)\s+([A-Za-z0-9_À-ɏͰ-Ͽ.]+)")
    for path in [ROOT / "Renewal.lean", *(ROOT / "Renewal").rglob("*.lean")]:
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                namespace = line.split(maxsplit=1)[1].strip()
            match = pattern.match(line.strip())
            if match:
                name = match.group(1)
                declarations.add(name if "." in name else f"{namespace}.{name}")
    return declarations


def identifier_is_declared(identifier: str, declarations: set[str]) -> bool:
    """Accept fully qualified names despite the lightweight namespace scan.

    The source scanner records the innermost namespace in files that use
    nested `namespace` commands.  Ledger identifiers are fully qualified, so
    compare the resulting declaration suffix as well as exact names.
    """
    return identifier in declarations or any(
        identifier.endswith(f".{declaration}") for declaration in declarations
    )


def main() -> int:
    errors: list[str] = []
    with CSV_PATH.open(encoding="utf-8", newline="") as handle:
        csv_rows = list(csv.DictReader(handle))
    json_rows = json.loads(JSON_PATH.read_text(encoding="utf-8"))
    if csv_rows != json_rows:
        errors.append("CSV and JSON ledgers are not identical record-for-record")
    declarations = lean_identifiers()
    labels = [row.get("source_label", "") for row in csv_rows]
    ids = [row.get("lean_identifier", "") for row in csv_rows if row.get("lean_identifier")]
    for duplicate, count in Counter(labels).items():
        if count > 1:
            errors.append(f"duplicate source label: {duplicate}")
    for duplicate, count in Counter(ids).items():
        if count > 1:
            errors.append(f"duplicate Lean identifier: {duplicate}")
    for index, row in enumerate(csv_rows, 2):
        missing = sorted(field for field in REQUIRED if field not in row)
        blank = sorted(field for field in REQUIRED - {"lean_identifier", "certificate_artifacts"}
                       if not row.get(field, "").strip())
        if missing or blank:
            errors.append(f"CSV line {index}: missing columns={missing}, blank fields={blank}")
        if row.get("status") not in VALID:
            errors.append(f"CSV line {index}: invalid status {row.get('status')!r}")
        module = row.get("module", "")
        if module and not module_path(module).is_file():
            errors.append(f"CSV line {index}: module does not exist: {module}")
        ident = row.get("lean_identifier", "")
        if ident and not identifier_is_declared(ident, declarations):
            errors.append(f"CSV line {index}: Lean identifier not found: {ident}")
        if row.get("status") in {"proved", "computer_certified"} and not ident:
            errors.append(f"CSV line {index}: {row['status']} requires a Lean identifier")
    counts = Counter(row["status"] for row in csv_rows)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Statement coverage passed ({len(csv_rows)} records): " +
          ", ".join(f"{status}={counts[status]}" for status in sorted(VALID)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
