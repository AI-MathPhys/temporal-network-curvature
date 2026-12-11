"""FIT IoT-LAB remote deployment helper (Grenoble M3 boards + power-monitoring profile).

Requires an approved FIT IoT-LAB account, registered SSH key in ~/.ssh/, and
authenticated ``iotlab-auth`` session. Will refuse cleanly with setup instructions
if remote credentials are not present.
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path


def check_iotlab_readiness(login: str | None = None) -> tuple[bool, list[str]]:
    missing: list[str] = []
    if shutil.which("iotlab-experiment") is None:
        missing.append("iotlab-experiment CLI not installed (pip install iotlabcli or run on grenoble.iot-lab.info)")
    if not (Path.home() / ".iotlabrc").exists():
        missing.append("~/.iotlabrc missing (run: iotlab-auth -u YOUR_LOGIN)")
    ssh_keys = list((Path.home() / ".ssh").glob("id_*")) if (Path.home() / ".ssh").exists() else []
    if not ssh_keys:
        missing.append("No SSH private/public keypair in ~/.ssh/ (run: ssh-keygen -t ed25519)")
    if login is None:
        missing.append("FIT IoT-LAB username not supplied (--login YOUR_LOGIN)")
    return (len(missing) == 0), missing


def build_iotlab_commands(
    *,
    name: str,
    n_nodes: int,
    duration_min: int,
    firmware_elf: str,
    site: str = "grenoble",
    profile_name: str = "curvature_energy",
) -> list[list[str]]:
    return [
        [
            "iotlab-profile", "addm3",
            "-n", profile_name,
            "-voltage", "-current", "-power",
            "-period", "8244", "-avg", "4",
        ],
        [
            "iotlab-experiment", "submit",
            "-n", name,
            "-d", str(duration_min),
            "-l", f"{n_nodes},archi=m3:at86rf231+site={site},{firmware_elf},{profile_name}",
        ],
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description="Deploy curvature firmware & energy profile to FIT IoT-LAB")
    parser.add_argument("--login", type=str, default=None, help="FIT IoT-LAB username")
    parser.add_argument("--site", type=str, default="grenoble")
    parser.add_argument("--n-nodes", type=int, default=16)
    parser.add_argument("--duration-min", type=int, default=60)
    parser.add_argument("--firmware", type=str, default="curvature.elf")
    parser.add_argument("--dry-run", action="store_true", help="Print exact IoT-LAB CLI commands without executing")
    args = parser.parse_args()

    cmds = build_iotlab_commands(
        name="curvature_physical_network",
        n_nodes=args.n_nodes,
        duration_min=args.duration_min,
        firmware_elf=args.firmware,
        site=args.site,
    )
    if args.dry_run:
        print(json.dumps({"commands": [" ".join(c) for c in cmds]}, indent=2))
        return

    ready, missing = check_iotlab_readiness(args.login)
    if not ready:
        print("FIT IoT-LAB hardware execution prerequisites missing:", file=sys.stderr)
        for m in missing:
            print(f"  - {m}", file=sys.stderr)
        sys.exit(2)

    for cmd in cmds:
        print("Executing:", " ".join(cmd))
        subprocess.run(cmd, check=True)


if __name__ == "__main__":
    main()
