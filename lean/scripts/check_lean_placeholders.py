#!/usr/bin/env python3
"""Check the library import graph and reject proof holes and local axioms."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OWNED = [
    ROOT / "Curvature.lean",
    *sorted((ROOT / "Curvature").rglob("*.lean")),
    *sorted((ROOT / "Audit").rglob("*.lean")),
]
PLACEHOLDER = re.compile(r"\b(?:(?:sorry|admit)\b|(?:by|exact)\?(?!\w))")
AXIOM_DECL = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|protected)\s+)?axioms?\b"
)


def strip_comments_and_strings(text: str) -> str:
    """Replace Lean comments and string/character contents with whitespace."""
    out: list[str] = []
    i = 0
    block_depth = 0
    line_comment = False
    string_quote: str | None = None
    while i < len(text):
        pair = text[i : i + 2]
        ch = text[i]
        if line_comment:
            if ch == "\n":
                line_comment = False
                out.append(ch)
            else:
                out.append(" ")
            i += 1
        elif block_depth:
            if pair == "/-":
                block_depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                block_depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif string_quote:
            if ch == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            elif ch == string_quote:
                string_quote = None
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif pair == "--":
            line_comment = True
            out.extend("  ")
            i += 2
        elif pair == "/-":
            block_depth = 1
            out.extend("  ")
            i += 2
        # A prime suffix on a Lean identifier (such as h') is not a quote.
        elif ch == '"' or (ch == "'" and (
            text[i + 2:i + 3] == "'" or
            (text[i + 1:i + 2] == "\\" and text[i + 3:i + 4] == "'")
        )):
            string_quote = ch
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def check_imports(sources: dict[Path, str]) -> list[str]:
    """The compiled axiom audit can only inspect modules imported by Curvature."""
    modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts): text
        for path, text in sources.items()
        if path.parent != ROOT / "Audit"
    }
    failures: list[str] = []
    pending = ["Curvature"]
    visited: set[str] = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        imports = re.findall(
            r"(?m)^\s*(?:public\s+)?import\s+(Curvature(?:\.\w+)*)\b", modules[name]
        )
        for target in imports:
            if target not in modules:
                failures.append(f"{name}: missing module {target}")
            else:
                pending.append(target)
    for name in sorted(modules.keys() - visited):
        failures.append(f"{name}: unreachable from import Curvature")
    return failures


def main() -> int:
    sources = {
        path: strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for path in OWNED
    }
    failures = check_imports(sources)
    for path, clean in sources.items():
        patterns = [PLACEHOLDER, AXIOM_DECL]
        for pattern in patterns:
            for match in pattern.finditer(clean):
                line = clean.count("\n", 0, match.start()) + 1
                token = match.group(0).strip().split()[0]
                failures.append(f"{path.relative_to(ROOT)}:{line}: prohibited `{token}`")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"Import and placeholder checks passed ({len(OWNED)} Lean source files scanned).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
