"""Release a live FABRIC slice cleanly after collecting permanent archives."""
from __future__ import annotations

import argparse
import sys

from .provision import check_fabric_readiness


def main() -> None:
    parser = argparse.ArgumentParser(description="Delete a live FABRIC slice cleanly")
    parser.add_argument("--slice-name", type=str, default="curvature-gossipsub")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    if args.dry_run:
        print(f"[dry-run] Would call fablib.get_slice({args.slice_name!r}).delete()")
        return

    ready, missing = check_fabric_readiness()
    if not ready:
        print("FABRIC credentials missing; cannot delete remote slice:", file=sys.stderr)
        for m in missing:
            print(f"  - {m}", file=sys.stderr)
        sys.exit(2)

    from fabrictestbed_extensions.fablib.fablib import FablibManager
    fablib = FablibManager()
    sl = fablib.get_slice(name=args.slice_name)
    sl.delete()
    print(f"Deleted FABRIC slice {args.slice_name!r}")


if __name__ == "__main__":
    main()
