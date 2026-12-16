from unittest.mock import patch
import tempfile
from pathlib import Path
import launch as l
import pytest


def test_unavailable():
    with (
        patch.object(l, "validate"),
        patch.object(l.cap, "status", return_value={"candidate": False}),
        patch.object(l, "api") as a,
        patch.object(l, "provision") as order,
    ):
        l.launch()
        a.assert_not_called()
        order.assert_not_called()


def test_partial_cleanup(tmp_path, monkeypatch):
    for k, f in [
        ("private", "state"),
        ("marker", "started"),
        ("finish", "finish"),
        ("pubkey", "pubkey"),
    ]:
        monkeypatch.setattr(l, k, tmp_path / f)
    l.private.mkdir()
    l.marker.touch()
    l.pubkey.write_text("ssh-ed25519 test-key demo")
    live = [dict(id=222, status="active", name="unrelated")]
    for i in (0, 2, 6):
        (l.private / f"create-{i}").touch()
        live.append(
            dict(
                id=300 + i,
                status="active",
                name=l.names[i],
                size_slug="c-4",
                region=dict(slug=l.sites[i]),
            )
        )
    keys = [
        dict(name="unrelated", id=199),
        dict(id=400, name=l.prefix, public_key=l.pubkey.read_text()),
    ]

    def api(kind, verb, *args, change=False):
        records = {"droplet": live, "ssh-key": keys}[kind]
        if verb == "list":
            return records.copy()
        assert change and verb == "delete" and args[-1] == "--force"
        records.remove(next(x for x in records if x["id"] == int(args[0])))

    monkeypatch.setattr(l, "api", api)
    assert len(l.owned()) == 3
    live[-1]["id"] = 129
    with pytest.raises(RuntimeError):
        l.clean()
    live[-1]["id"] = 306
    assert l.clean() and l.clean()
    assert [d["id"] for d in live] == [222] and [k["id"] for k in keys] == [199]


def test_single_launch(tmp_path, monkeypatch):
    monkeypatch.setattr(l, "marker", tmp_path / "started.json")
    l.marker.touch()
    with pytest.raises(RuntimeError, match="already launched"):
        l.validate()
