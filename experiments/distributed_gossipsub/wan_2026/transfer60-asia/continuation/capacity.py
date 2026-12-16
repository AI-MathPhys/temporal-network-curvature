"""Read-only availability check. No reservations, key management, or changes."""

from pathlib import Path
import json, subprocess, os, datetime

base = Path(__file__).resolve().parent
private = Path(os.environ["LOCALAPPDATA"]) / "tnc-confirm60-261214"
prefix = "tnc-confirm60-261214"
config = private / "do.yaml"
private = private / "boot4"
cli = base.parent.parent / "r8work-261213" / "cli" / "doctl.exe"
original = ["sfo2", "nyc1", "sgp1", "lon1"]


def read(*parts):
    if parts not in [
        ("compute", "size", "list"),
        ("account", "get"),
        ("compute", "droplet", "list"),
    ]:
        raise ValueError("read-only capacity check")
    if not config.exists():
        raise RuntimeError("Study sign-in needed")
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.upper().startswith(("DIGITALOCEAN_", "DOCTL_"))
    }
    r = subprocess.run(
        [
            str(cli),
            "--config",
            str(config),
            "--context",
            prefix,
            "--http-retry-max",
            "1",
            "--output",
            "json",
            *parts,
        ],
        capture_output=True,
        env=env,
        timeout=60,
    )
    if r.returncode:
        raise RuntimeError(
            "Could not read "
            + " ".join(parts)
            + " via the study context, check sign-in and scopes"
        )
    return json.loads(r.stdout)


def status():
    account = read("account", "get")
    if isinstance(account, list):
        (account,) = account
    fleet = read("compute", "droplet", "list")
    sizes = read("compute", "size", "list")
    if not isinstance(fleet, list):
        raise ValueError("no fleet listing")
    entries = [x for x in sizes if x["slug"] == "c-4"]
    if len(entries) != 1:
        raise ValueError("No unique listing for c-4")
    size = entries[0]
    ok = (
        size["available"]
        and size["vcpus"] == 4
        and size["memory"] == 8192
        and 0 < size["price_hourly"] <= 0.125
    )
    slots = account["droplet_limit"] - len(fleet)
    missing = [site for site in original if site not in size["regions"]]
    prior = (
        any(x["name"].startswith(prefix + "-") for x in fleet)
        or (private / "first-start").exists()
        or (base / "started.json").exists()
    )
    return dict(
        utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        free_slots=slots,
        hourly=size["price_hourly"],
        catalog_ok=ok,
        missing=missing,
        sfo2_listed="sfo2" in size["regions"],
        prior_launch=prior,
        candidate=account["status"] == "active"
        and slots >= 8
        and ok
        and not prior
        and not missing,
    )


if __name__ == "__main__":
    print(json.dumps(status()))
