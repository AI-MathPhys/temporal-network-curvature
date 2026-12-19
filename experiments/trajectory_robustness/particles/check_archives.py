"""Check all six files and the data streams inside the three nested ZIPs."""

import argparse
import csv
import io
import sys
from pathlib import Path
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from recover import HERE, digest


def check(root):
    with (HERE / "sources.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if r["source"] == "particles"]
    assert len(rows) == 6
    for row in rows:
        file = root / row["local_path"]
        if (
            file.stat().st_size != int(row["downloaded_bytes"])
            or digest(file) != row["sha256"]
        ):
            raise ValueError(file)
        if file.suffix != ".zip":
            continue
        expected = {
            "experimental_data.zip": 29,
            "simulation_data_part1.zip": 62,
            "simulation_data_part2.zip": 47,
        }[file.name]
        ext = ".csv" if expected == 29 else ".dat"
        with ZipFile(file) as archive:
            names = [
                n
                for n in archive.namelist()
                if n.endswith(ext + ".zip") and not n.startswith("__")
            ]
            assert len(names) == len(set(names)) == expected
            for name in names:
                with ZipFile(io.BytesIO(archive.read(name))) as inner:
                    records = [
                        q
                        for q in inner.namelist()
                        if q.endswith(ext) and not q.startswith("__")
                    ]
                    if len(records) != 1 or inner.getinfo(records[0]).file_size == 0:
                        raise ValueError(name)
                    corrupt = inner.testzip()
                    if corrupt:
                        raise ValueError((name, corrupt))
            print(file.name, len(names), "nested archives passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    check(parser.parse_args().root)
