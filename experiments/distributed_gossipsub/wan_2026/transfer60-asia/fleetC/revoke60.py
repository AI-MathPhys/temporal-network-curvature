"""Revoke just this isolated doctl OAuth session after verified cloud teardown."""

from launch import (
    owned,
    study_key,
    prefix,
    private,
    cap,
    env,
    base,
    check,
    marker,
    cleared,
    names,
)

doctl = str(cap.cli)
import subprocess, urllib.parse, urllib.request, urllib.error


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def main():
    check(not marker.exists() or cleared.exists(), "Finish verified teardown first")
    check(not owned() and study_key() is None, "Resources remain")
    print("Verified no remaining study resources", flush=True)
    cfg = cap.config
    cli = [doctl, "--config", str(cfg), "--context", prefix, "auth"]
    token = subprocess.check_output(
        cli + ["token"], text=True, env=env, stderr=subprocess.DEVNULL
    ).strip()
    assert token.startswith("doo_v1_") and len(token.split()) == 1
    client = urllib.request.build_opener(NoRedirect())
    auth = {"Authorization": "Bearer " + token}

    def test():
        try:
            req = urllib.request.Request(
                "https://api.digitalocean.com/v2/droplets?per_page=1", headers=auth
            )
            with client.open(req, timeout=20) as r:
                return r.status
        except urllib.error.HTTPError as e:
            return e.code

    assert test() == 200
    req = urllib.request.Request(
        "https://cloud.digitalocean.com/v1/oauth/revoke",
        urllib.parse.urlencode({"token": token}).encode(),
        auth,
        method="POST",
    )
    with client.open(req, timeout=20) as response:
        assert response.status in (200, 204)
    if test() != 401:
        raise RuntimeError("Revocation not confirmed")
    print(
        "OAuth access revoked, confirmed HTTP 401 with the previously valid token",
        flush=True,
    )
    subprocess.run(
        cli + ["remove"], capture_output=True, env=env, check=True, timeout=15
    )
    if cfg.exists():
        cfg.unlink()
    for name in ["worker", "worker.pub", "hosts", "inventory.json", "wg.json"] + [
        n + ext for n in names for ext in [".hosts", ".sh", ".proof"]
    ]:
        (private / name).unlink(missing_ok=True)
        (cap.config.parent / name).unlink(missing_ok=True)
        for previous in ('boot2','boot3','boot4','boot5'):
            (cap.config.parent / previous / name).unlink(missing_ok=True)
    (base / "revoked").touch()
    print("Temporary access removed", flush=True)


if __name__ == "__main__":
    main()
