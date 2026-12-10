"""Command-line diagnostic entry point: ``tnc-info [--check]``."""
from __future__ import annotations

import argparse
import platform
import sys

import numpy as np

from . import __version__
from .multiplicity import abel_efficiency_difference, local_efficiency_per_contact, rank_tail_spectrum, threshold_response
from .paths import get_paths
from .twohop import exact_twohop_operator, exact_twohop_with_certified_ub


def run_self_check() -> None:
    """Run fast (<1 s) analytical verification of the curvature principle and two-hop bounds."""
    # 1. Six-contact schematic (p = 0.5)
    c_disp = np.ones(6, dtype=np.int64)
    c_conc = np.array([3, 3], dtype=np.int64)
    psi1 = threshold_response(1, 0.5, 8)
    psi2 = threshold_response(2, 0.5, 8)
    assert abs(local_efficiency_per_contact(c_disp, psi1) * 6 - 3.0) < 1e-12
    assert abs(local_efficiency_per_contact(c_conc, psi1) * 6 - 1.75) < 1e-12
    assert abs(local_efficiency_per_contact(c_conc, psi2) * 6 - 1.0) < 1e-12
    # Exact Abel identity check
    diff_direct = local_efficiency_per_contact(c_conc, psi1) - local_efficiency_per_contact(c_disp, psi1)
    diff_abel = abel_efficiency_difference(c_conc, c_disp, psi1)
    assert abs(diff_direct - diff_abel) < 1e-14

    # 2. Exact two-hop 3-node counterexample (p = 0.5): exact = 0.375 vs flawed sweep = 0.4375
    seg_t = np.array([1.0, 2.0, 3.0], dtype=np.float64)
    seg_ptr = np.array([0, 2, 4, 6], dtype=np.int64)
    seg_flat = np.array([0, 1, 1, 2, 1, 2], dtype=np.int64)
    _, g1, _, g2_exact, _ = exact_twohop_operator(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
    n2, n_ub, _, _ = exact_twohop_with_certified_ub(seg_t, seg_ptr, seg_flat, 3, 10.0, 0, 0.5)
    assert abs(g1 - 0.5) < 1e-12
    assert abs(g2_exact - 0.375) < 1e-12
    assert abs(n2 - 1.875) < 1e-12
    assert n_ub >= n2 - 1e-12

    print("Self-check PASSED:")
    print("  - 6-contact schematic (p=0.5): 1-hit 3.00 -> 1.75; 2-hit 0.00 -> 1.00")
    print(f"  - Exact Abel curvature identity residual: {abs(diff_direct - diff_abel):.2e}")
    print(f"  - Exact two-hop counterexample (p=0.5): T_12 = {g2_exact:.6f} (exact 0.375), N_2={n2:.4f} <= N_UB={n_ub:.4f}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="tnc-info", description="Temporal Network Curvature diagnostics")
    parser.add_argument("--check", action="store_true", help="Run fast numerical self-check of core identities")
    args = parser.parse_args(argv)

    p = get_paths()
    print(f"temporal-network-curvature {__version__}")
    print(f"  Python     : {platform.python_version()}")
    print(f"  Repo root  : {p.repo_root}")
    print(f"  Data dir   : {p.data_dir} (exists={p.data_dir.exists()})")
    print(f"  Atlas dir  : {p.atlas_dir} (exists={p.atlas_dir.exists()})")
    if args.check:
        run_self_check()
    return 0


if __name__ == "__main__":
    sys.exit(main())
