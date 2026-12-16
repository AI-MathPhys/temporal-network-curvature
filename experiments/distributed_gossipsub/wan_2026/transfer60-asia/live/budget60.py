"""Local planning and runtime budget guard, USD. Does not provision anything."""

import time
import json
from pathlib import Path
from capacity import private, base

start_file = private / "first-start"
txfile = base / "tx.txt"


def estimate(hours, tx):
    if not 0 <= hours < 1e8 or not 0 <= tx < 1e8:
        raise ValueError("invalid counters")
    # No allowance credited. Reserve $2.50 for taxes and teardown.
    subtotal = 0.10 + hours * 1.0 + tx * 0.01  # include failed setup rounded up
    return dict(
        hours=hours,
        total_tx_GiB=tx,
        pre_tax_estimate=subtotal,
        stop=subtotal >= 7.50 or hours >= 6.15,
    )


def status():
    elapsed = time.time() - float(start_file.read_text())
    return estimate(elapsed / 3600, float(txfile.read_text()) if txfile.exists() else 0)


def usage_update(path):
    res = json.loads((path / "resources.json").read_text())
    if len(res) != 8:
        raise RuntimeError("missing host counters")
    sent = sum(
        int(x["after"][nic].split()[9]) for x in res for nic in ("eth0:", "eth1:")
    )
    gib = sent / 2**30
    if txfile.exists() and gib < float(txfile.read_text()):
        raise RuntimeError("network counter reset")
    temp = txfile.with_suffix(".partial")
    temp.write_text(str(gib))
    temp.replace(txfile)
    return status()


if __name__ == "__main__":
    print(status())
