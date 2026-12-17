# Georgia Tech Robotarium Physical Swarm Programme

Implements the two-phase response-dependent collective navigation benchmark inside the
official Georgia Tech `robotarium_python_simulator` (v2.1.0, official CVXOPT unicycle
barrier certificates with arena boundary constraints):

- **Task A (`single_cue`)**: Concave single-hit destination cue acquisition ($\Psi_1(c)=1-(1-p)^c$).
- **Task B (`uncertain_evidence`)**: Noisy 2D Gaussian destination measurements ($z_k = x^\star + \mathcal{N}(0, \sigma^2 I)$) requiring confidence accumulation ($c \ge 3$) before navigating to non-overlapping physical target slots.
- **Matched encounter schedules**: `persistent`, `random`, and `rotating` (1-factorization round-robin) with state-independent motion during the 60 s information phase and episode-based proximity detection with duration and hysteresis thresholds.

## Run Full 360-Trial Official Simulator Factorial Benchmark

```bash
python -m experiments.physical_robotarium.experiment --workers 10
python -m experiments.physical_robotarium.prediction
python -m experiments.physical_robotarium.analyze
```

## Hardware experiments and results

See the [hardware archive](physical_runs/) for the exact submitted scripts, completed navigation study, video trajectories and the subsequent capacity study. The labels Task A and Task B above refer to response rules within the navigation benchmark.
