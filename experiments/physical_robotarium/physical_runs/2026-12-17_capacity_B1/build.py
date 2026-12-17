"""Build the offline queue and freeze the predictions before validating the batch."""
import hashlib
import json
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parent
ARMS = ["A1", "B1", "A2", "B2"]
COUNTS = {"A": [4, 4, 1, 1, 1, 1], "B": [3, 3, 2, 2, 2, 0]}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def save(p, s):
    data = s.encode("utf8")
    if p.exists() and p.read_bytes() != data:
        raise FileExistsError(f"New protocol version required for {p}")
    if not p.exists():
        p.write_bytes(data)


def build():
    source = ROOT / "controller.py"
    text = source.read_text(encoding="utf8")
    folder = ROOT / "scripts"
    folder.mkdir(exist_ok=True)
    rng = random.Random(453019)
    rows = []
    for seed in range(930001, 930011):
        order = ARMS.copy()
        rng.shuffle(order)
        for arm in order:
            schedule, capacity = arm[0], int(arm[1])
            name = f"tncb_{schedule}_k{capacity}_{seed}"
            path = folder / (name + ".py")
            script = text.replace('SCHEDULE = "A"', f'SCHEDULE = "{schedule}"').replace(
                'CAPACITY = 1', f'CAPACITY = {capacity}').replace('SEED = 930001', f'SEED = {seed}')
            compile(script, str(path), "exec")
            save(path, script)
            predicted = sum(min(n, capacity) for n in COUNTS[schedule])
            rows.append(dict(order=len(rows)+1, name=name, seed=seed, schedule=schedule,
                             capacity=capacity, predicted=predicted, robots=8, estimate_s=600,
                             title=f"TNC B1 {schedule} K{capacity} seed {seed}",
                             description=f"TNC capacity study, schedule {schedule}, K={capacity}, seed {seed}. "
                             "Two beacons make six tours. Twelve virtual task offers require measured "
                             "proximity. Six recipients execute accepted shuttle tasks in separate lanes. "
                             "Full initialization, boundary and collision barriers, wheel limits and final stop. "
                             "Please retain stdout and video.",
                             file="scripts/"+path.name, sha256=digest(path)))
    plan = dict(protocol="TNC-B1", simulator_commit="2b1b6136a242c164e53081b794ebf10d904cbaae",
                template_sha256=digest(source), allocation=COUNTS, order_rng=453019,
                predictions="Accepted A1=6 B1=5 A2=8 B2=10. Predict A1>B1 and A2<B2 for physical completions.",
                primary="Number of completed checkpoint-return cycles across six recipients by the fixed deadline.",
                analysis="Within each seed use A1-B1, A2-B2 and (A1-B1)-(A2-B2). Require both opposite directions. "
                "Bootstrap 10000 complete paired seed blocks with replacement (seed 92017). "
                "Report every failure and incomplete block separately. Keep physical zeros. No substitution by accepted counts.",
                trials=rows)
    save(ROOT/"plan.json", json.dumps(plan, indent=2)+"\n")
    return rows


if __name__ == "__main__":
    print("Planned",len(build()),"local scripts",digest(ROOT/"plan.json"))
