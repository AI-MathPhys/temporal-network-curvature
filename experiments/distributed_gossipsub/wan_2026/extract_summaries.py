"""Export the original trial metrics without host inventories or raw network events."""

import hashlib
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parent


def export(folder):
    for name, meta in json.loads((ROOT / "archives.json").read_text()).items():
        source = folder / name
        with source.open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != meta["sha256"]:
                raise ValueError(name)
        output = ROOT / "summaries" / (source.stem + ".jsonl")
        output.parent.mkdir(exist_ok=True)
        with (
            zipfile.ZipFile(source) as bundle,
            output.open("w", encoding="utf8", newline="\n") as out,
        ):
            for path in sorted(bundle.namelist()):
                if not path.endswith("/summary.json"):
                    continue
                data = bundle.read(path)
                trial = json.loads(data)
                if trial["run"] != path.split("/")[-2]:
                    raise ValueError(path)
                record = {
                    "source": path,
                    "sha256": hashlib.sha256(data).hexdigest(),
                    "metrics": trial,
                }
                out.write(
                    json.dumps(record, separators=(",", ":"), allow_nan=False) + "\n"
                )


if __name__ == "__main__":
    export(Path(sys.argv[1]))
