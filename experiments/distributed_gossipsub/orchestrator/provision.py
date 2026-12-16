"""FABRIC multi-site L2STS slice provisioning orchestrator via FABlib.

Implements the two-site experimental WAN template (4 VMs across 2 physically
separated FABRIC sites, dedicated experimental NICs on 10.77.0.0/24 via L2STS).
Preserves the SSH management network separately from experimental GossipSub traffic.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path


def check_fabric_readiness() -> tuple[bool, list[str]]:
    missing: list[str] = []
    try:
        import fabrictestbed_extensions  # noqa: F401
    except ImportError:
        missing.append("fabrictestbed_extensions not installed (run inside FABRIC JupyterHub or pip install fabrictestbed-extensions)")
    rc = os.environ.get("FABRIC_RC", str(Path.home() / "work" / "fabric_config" / "fabric_rc"))
    if not Path(rc).exists():
        missing.append(f"FABRIC config not found at {rc} (enroll via CILogon at portal.fabric-testbed.net)")
    return (len(missing) == 0), missing


def provision_l2sts_slice(
    *,
    slice_name: str,
    sites: list[str],
    vms_per_site: int = 2,
    cores: int = 8,
    ram_gb: int = 16,
    disk_gb: int = 30,
    subnet_cidr: str = "10.77.0.0/24",
    dry_run: bool = False,
) -> dict[str, object]:
    if len(sites) != 2:
        raise ValueError("L2STS connects exactly two FABRIC sites; use FABNetv4 for >=3 sites.")
    if len(set(sites)) != 2:
        raise ValueError("Choose two distinct FABRIC sites.")
    if min(vms_per_site, cores, ram_gb, disk_gb) <= 0:
        raise ValueError("VM count and resource sizes must be positive.")
    from ipaddress import IPv4Network
    network = IPv4Network(subnet_cidr)
    if 10 + 2 * vms_per_site > network.num_addresses - 1:
        raise ValueError("Subnet does not have enough usable addresses starting at offset 10.")

    manifest = {
        "slice_name": slice_name,
        "network_service": "L2STS",
        "sites": sites,
        "subnet": subnet_cidr,
        "nodes": [],
    }
    host_idx = 0
    for s_idx, site in enumerate(sites):
        for v_idx in range(vms_per_site):
            manifest["nodes"].append({
                "name": f"host-{s_idx}-{v_idx}",
                "site": site,
                "cores": cores,
                "ram_gb": ram_gb,
                "disk_gb": disk_gb,
                "exp_ip": str(network.network_address + 10 + host_idx),
            })
            host_idx += 1

    if dry_run:
        return manifest

    ready, missing = check_fabric_readiness()
    if not ready:
        print("FABRIC provisioning prerequisites missing:", file=sys.stderr)
        for m in missing:
            print(f"  - {m}", file=sys.stderr)
        sys.exit(2)

    from ipaddress import IPv4Address, IPv4Network
    from fabrictestbed_extensions.fablib.fablib import FablibManager

    fablib = FablibManager()
    sl = fablib.new_slice(name=slice_name)
    nodes = []
    interfaces = []
    for nspec in manifest["nodes"]:
        node = sl.add_node(
            name=nspec["name"],
            site=nspec["site"],
            cores=nspec["cores"],
            ram=nspec["ram_gb"],
            disk=nspec["disk_gb"],
        )
        nic = node.add_component(model="NIC_Basic", name="experimental-nic")
        nodes.append(node)
        interfaces.append(nic.get_interfaces()[0])

    sl.add_l2network(name="experimental-wan", interfaces=interfaces, type="L2STS")
    sl.submit()

    subnet = IPv4Network(subnet_cidr)
    for nspec, node, iface in zip(manifest["nodes"], nodes, interfaces):
        node.ip_addr_add(addr=IPv4Address(nspec["exp_ip"]), subnet=subnet, interface=iface)
        nspec["ssh_command"] = node.get_ssh_command()

    return manifest


def main() -> None:
    parser = argparse.ArgumentParser(description="Provision a two-site FABRIC L2STS slice")
    parser.add_argument("--slice-name", type=str, default="curvature-gossipsub")
    parser.add_argument("--sites", nargs=2, default=["STAR", "TACC"])
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--vms-per-site", type=int, default=2)
    parser.add_argument("--cores", type=int, default=8)
    parser.add_argument("--ram-gb", type=int, default=16)
    parser.add_argument("--disk-gb", type=int, default=30)
    parser.add_argument("--subnet", default="10.77.0.0/24")
    parser.add_argument("--manifest-out", type=Path, default=Path(__file__).parent.parent / "manifests" / "slice_manifest.json")
    args = parser.parse_args()

    manifest = provision_l2sts_slice(
        slice_name=args.slice_name, sites=args.sites, dry_run=args.dry_run,
        vms_per_site=args.vms_per_site, cores=args.cores, ram_gb=args.ram_gb,
        disk_gb=args.disk_gb, subnet_cidr=args.subnet,
    )
    args.manifest_out.parent.mkdir(parents=True, exist_ok=True)
    args.manifest_out.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote FABRIC slice manifest ({'dry-run' if args.dry_run else 'live'}) -> {args.manifest_out}")


if __name__ == "__main__":
    main()
