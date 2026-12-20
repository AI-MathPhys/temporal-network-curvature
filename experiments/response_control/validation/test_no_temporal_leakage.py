from candidate_interventions import splits
from common_rc import HERE, OUT, json, pd


def test_chronology():
    for n in range(3, 7):
        d = dict(splits(n))
        assert max(d["train"]) < min(d["validation"]) < min(d["test"])


def test_generalization_groups():
    x = pd.read_csv(OUT / "generalization.csv").merge(pd.read_csv(OUT / "sources.csv"))
    assert x[x.protocol == "fold"].groupby("family")["level"].nunique().max() == 1


def test_frozen():
    import hashlib

    lock = json.loads((OUT / "loopback_lock.json").read_text())
    assert (
        lock["sha256"]
        == hashlib.sha256(
            (HERE / "benchmarks/loopback.py").read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
    )
    x = pd.read_csv(OUT / "prospective_validation.csv")
    assert x.block.nunique() == lock["blocks"]
    assert len(x[x["mode"] == "reset"]) == len(lock["menu"]) * lock["blocks"]
