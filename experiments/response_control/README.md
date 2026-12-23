# Reproducing Figure 6 and Supplementary Part H

[Panel-by-panel evidence](../../data/response_control/) · [Public checks](../../tests/test_intervention_figures.py) · [Lean proof of H.1](../../lean/Curvature/Response/Regret.lean)

## Public inputs

Use Python 3.12 from the repository root. The first check uses only the archived estimates. The second verifies the WAN measurements and paired contrasts without contacting a cloud service.

```sh
python -m pip install -e . pytest pyarrow
python -m pytest -q tests/test_intervention_figures.py
python experiments/distributed_gossipsub/wan_2026/resource_sub/results_1284/verify.py
```

To recompute the cost and transfer tables from the published spectra, run the following Python snippet from the repository root. It writes results to a new temporary directory. The two copied files provide the response-heterogeneity and provisioning inputs.

```python
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

work = Path(tempfile.mkdtemp(prefix="atlas-decisions-"))
source = Path("data/response_control/resources")
for name in ("heterogeneity.csv", "matched_replay.csv"):
    shutil.copy2(source / name, work / name)
env = dict(os.environ, SERVICE_OUTPUT=str(work), RC_WORK=str(work))
for name in ("cost_heterogeneity.py", "drift_decomposition.py"):
    script = Path("experiments/response_control/resources") / name
    subprocess.run([sys.executable, script], env=env, check=True)
print(work)
```

## Starting from provider data

Keep source files and working paths outside the repository. Observe the [source terms](../../docs/atlas_v1.3/DATA_LICENSES.md). Set `RC_WORK` to a private scratch directory and `SERVICE_OUTPUT` to a fresh results directory. Use the submitted tables for the public checks above.

- **Contact schedules.** The [block loader](prepare_blocks.py) reads a private JSON mapping each `dataset_id` in [sources.csv](../../data/response_control/sources.csv) to the local file path. [Candidate interventions](candidate_interventions.py) and [feasibility constraints](feasibility_constraints.py) define the edits. For a full rebuild use a separate checkout, add `experiments/response_control` to `PYTHONPATH` and install scikit-learn and NetworkX. Run `prepare_blocks.py PATHS.json`, `benchmarks/atlas.py`, `benchmarks/decisions.py` and `resources/heterogeneity.py` in that order. Their intermediate outputs are inputs to the cost and transfer scripts.
- **Human contacts and ants.** [Contact prioritization](resources/contact_prioritization.py) lists the six filenames expected in `HUMAN_PROXIMITY_DIR` for the [SocioPatterns deployments](https://sociopatterns.org/datasets/). The ant evaluation reads the [worker measurements](../../data/stroeymeyt2018_ant_level_qpcr.csv). [Operational checks](resources/contact_tracing_operational.py) cover reactive tracing, contact history and site-day ranking.
- **Practice.** Point `DUOLINGO_CSV` to the compressed [Settles and Meeder learning records](https://doi.org/10.7910/DVN/N8XJME) and run [the recall analysis](resources/human_learning_duolingo.py).
- **Advertising.** Point `STAR_DIGITAL_CSV` to the authorized CSV for Yildiz and Narayanan, *Star Digital*, Stanford GSB case M-347, and run [the arm comparison](resources/randomized_outreach_star.py). Only aggregate results are supplied here.

The public schedules and summaries support numerical checks. Regenerating them from participant-level records requires the corresponding provider inputs.
