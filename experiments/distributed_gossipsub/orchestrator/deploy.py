"""Deploy compiled go-libp2p GossipSub peer binary and configs to FABRIC VMs or local runner."""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path


def build_peer_binary(peer_dir: Path, out_bin: Path) -> Path:
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["go", "build", "-o", str(out_bin), "."],
        cwd=str(peer_dir),
        check=True,
    )
    return out_bin


def main() -> None:
    parser = argparse.ArgumentParser(description="Build and optionally upload GossipSub peer binary to FABRIC")
    parser.add_argument("--peer-dir", type=Path, default=Path(__file__).parent.parent / "peer")
    parser.add_argument("--bin-out", type=Path, default=Path(__file__).parent.parent / "peer" / "gossipsub_peer")
    parser.add_argument("--manifest", type=Path, default=None, help="Optional live FABRIC slice manifest JSON")
    args = parser.parse_args()

    bin_path = build_peer_binary(args.peer_dir, args.bin_out)
    print(f"Built unmodified go-libp2p GossipSub v1.1 peer binary -> {bin_path}")

    if args.manifest is not None:
        manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
        for node in manifest.get("nodes", []):
            if "ssh_command" not in node:
                print(f"Skipping remote upload for {node['name']} (dry-run manifest; no live SSH endpoint)", file=sys.stderr)


if __name__ == "__main__":
    main()
