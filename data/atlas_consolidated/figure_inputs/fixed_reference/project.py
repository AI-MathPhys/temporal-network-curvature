"""Recreate the fixed-reference display from archived data, using Python 3.12."""
from pathlib import Path
import os
os.environ.setdefault("NUMBA_NUM_THREADS", "1")
import json
import numpy as np
import pandas as pd
import umap
from sklearn.preprocessing import StandardScaler

root = Path(__file__).resolve().parent
target = "rescan:mangal-repository"

def table(name):
    frame = pd.read_csv(root / name, float_precision="round_trip", index_col="network_id")
    assert frame.index.is_unique and len(frame) == 387
    return frame

old = table("reference_input.csv")
new = table("corrected_input.csv").loc[old.index]
assert old.columns.equals(new.columns) and old.shape == (387, 9)
same = old.index != target
np.testing.assert_allclose(old[same], new[same], atol=1e-12, rtol=0)
options = json.loads((root / "reference_parameters.json").read_text())
scaler = StandardScaler().fit(old)
model = umap.UMAP(**options["parameters"])
reference = model.fit_transform(scaler.transform(old))
coords = table("reference_coordinates.csv")
assert coords.index.equals(old.index)
xy = coords[["reference_x", "reference_y"]].to_numpy()
error = float(np.abs(reference - xy).max())
assert error < 1e-5, error
projected = model.transform(scaler.transform(new.loc[[target]]))[0]
np.testing.assert_allclose(projected, [-0.14856932, 10.5270815], atol=1e-5, rtol=0)
coords["display_x"], coords["display_y"] = xy.T
coords.loc[target, ["display_x", "display_y"]] = projected
coords["placement"] = np.where(same, "reference", "projected")
assert (coords.loc[same,"reference_region"] == coords.loc[same,"region_k9"]).all()
assert tuple(coords.loc[target, ["reference_region", "region_k9"]]) == (3, 2)
coords.to_csv(root / "display_coordinates.csv", lineterminator="\n")
print("Maximum error for reference coordinates", error)
print(coords.loc[target])
