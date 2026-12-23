import os, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from common_rc import TMP, OUT, REPO, seed, stream

DATA = Path(os.environ.get("SERVICE_OUTPUT", OUT / "resources")).resolve()
WORK = TMP / "resources"
for path in [DATA, WORK]:
    path.mkdir(exist_ok=True, parents=True)
