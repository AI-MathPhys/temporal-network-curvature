"""Public input acquisition and integrity checks. No credentials are used."""

from pathlib import Path
import argparse, hashlib, subprocess

BASE = Path(__file__).resolve().parents[2]
OUT = BASE / "data/pollination"
OUT.mkdir(exist_ok=True, parents=True)
BLUE = "fruit_set_multiple_visits_experiments_JAPPL-2020-00197.csv"
FILES = {
    BLUE: (
        "https://zenodo.org/records/3987488/files/" + BLUE,
        "d54646e67a7bdd986f27195954b77abf07631cb0d0863ba7edadcf99e32a1f2e",
    ),
    "blue_priority.csv": (
        "https://raw.githubusercontent.com/liamkendall/berrymixer/1de2c1da31ece2cc1e20e0a3d0885044a201ed10/data/blue_priority.csv",
        "84cadf9698a129ede425a567cb02095ff2c801123d93c584a7872924fbc4a0cd",
    ),
    "fruit-set.csv": (
        "https://ndownloader.figshare.com/files/24866486",
        "654eb061f11e4ba0540183aaab5a438a1ee959074659641deea95722330b780c",
    ),
    "seed-count.csv": (
        "https://ndownloader.figshare.com/files/24866483",
        "292536e1072259368f954cd15791213fa2d22f5a3f257c4d6d96e9547f4113c1",
    ),
    "survival-data.csv": (
        "https://ndownloader.figshare.com/files/24866480",
        "7e90f246071cee42bbad5505cf2308c52db5f11fefc6546db2e9128bede1ad3a",
    ),
    "kaiser.xlsx": (
        "https://www.ecologia.ib.usp.br/iwdb/data/plant_pollinator/excel/Kaiser_Bunbury_et_al_2017.xlsx",
        "24ba0b77712906f25e112a88005209f95f0fd87f9dd24fb651bb87ed84016f6c",
    ),
}


def check(folder, download=False):
    folder.mkdir(parents=True, exist_ok=True)
    for name, (url, expected) in FILES.items():
        f = folder / name
        if not f.exists() and download:
            subprocess.run(
                ["curl", "-fLsS", "--retry", "2", url, "-o", str(f)], check=True
            )
        if hashlib.sha256(f.read_bytes()).hexdigest() != expected:
            raise ValueError("Unexpected input for " + name)
    return folder


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("raw", type=Path)
    args = parser.parse_args()
    check(args.raw, True)
