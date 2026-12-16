"""Local regression tests for the standalone submission (no hardware access)."""
import importlib.util
from pathlib import Path
import numpy as np
import pytest

spec = importlib.util.spec_from_file_location('submission', Path(__file__).with_name('submit_physical_template.py'))
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)


def test_encounters_require_full_duration_and_separation():
    detector = s.EncounterDetector()
    xy = np.vstack([np.arange(8) * 2.0, np.zeros(8)])
    xy[:, 1] = [0.22, 0.0]
    for step in range(10):
        assert detector.update(xy, step * 0.033) == []
    event = detector.update(xy, 0.330)
    assert len(event) == 1 and event[0]['time_s'] - event[0]['start_s'] >= 0.30
    for step in range(11, 40):
        assert detector.update(xy, step * 0.033) == []
    xy[:, 1] = [0.31, 0.0]
    assert detector.update(xy, 1.4) == []
    xy[:, 1] = [0.22, 0.0]
    assert detector.update(xy, 1.8) == []
    xy[:, 1] = [0.35, 0.0]
    assert detector.update(xy, 2.0) == []
    xy[:, 1] = [0.22, 0.0]
    assert detector.update(xy, 2.1) == []
    assert len(detector.update(xy, 2.4)) == 1


def test_short_contacts_do_not_accumulate():
    detector = s.EncounterDetector()
    xy = np.vstack([np.arange(8) * 2.0, np.zeros(8)])
    for k in range(20):
        xy[:, 1] = [0.22 if k % 2 == 0 else 0.29, 0.0]
        assert detector.update(xy, k * 0.2) == []


@pytest.mark.parametrize('organization', ['persistent', 'rotating'])
def test_pairings_and_waypoints(organization):
    pairs = s.build_pairings(20261211, organization)
    for epoch in pairs:
        assert sorted(robot for pair in epoch for robot in pair) == list(range(8))
    for time_s in np.linspace(0, 72, 300):
        goals = s.information_goals(time_s, pairs, organization)
        assert np.all(goals >= s.GOAL_MIN[:, None]) and np.all(goals <= s.GOAL_MAX[:, None])
    counts = np.zeros(8, dtype=int)
    for epoch in pairs:
        for a, b in epoch[:2]:
            counts[b] += 1
    assert sorted(counts[2:]) == ([0, 0, 0, 0, 6, 6] if organization == 'persistent' else [2] * 6)


def test_wheel_limits_preserve_global_command_direction():
    commands = np.array([[.18, -.18, .0], [3.14, -3.14, 4.0]])
    limited = s.limit_wheel_speeds(commands, .11)
    wheels = np.vstack([limited[0] - .055 * limited[1], limited[0] + .055 * limited[1]])
    assert np.max(np.abs(wheels)) <= s.WHEEL_RIM_SPEED_LIMIT + 1e-12
    ratios = limited[commands != 0] / commands[commands != 0]
    assert np.allclose(ratios, ratios[0])


def test_navigation_goals_stay_inside_arena():
    offsets = np.zeros((2, 8))
    for confidence in (np.zeros(8, dtype=bool), np.ones(8, dtype=bool)):
        goals = s.navigation_goals(confidence, [np.array([100., -100.])] * 8, offsets)
        assert np.all(goals >= s.GOAL_MIN[:, None]) and np.all(goals <= s.GOAL_MAX[:, None])


def test_invalid_condition_rejected_before_robotarium(monkeypatch):
    monkeypatch.setattr(s, 'CONDITION_ORGANIZATION', 'typo')
    monkeypatch.setattr(s.robotarium, 'Robotarium', lambda **kw: pytest.fail('Robotarium created'))
    with pytest.raises(ValueError, match='organization'):
        s.main()


def test_export_failure_still_stops_official_simulator(monkeypatch, tmp_path):
    instances = []
    original = s.robotarium.Robotarium
    class ObservedRobotarium(original):
        def __init__(self, **kwargs):
            super().__init__(**kwargs)
            instances.append(self)
    def fail_export(*args, **kwargs):
        raise OSError('injected export failure')
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(s.robotarium, 'Robotarium', ObservedRobotarium)
    monkeypatch.setattr(Path, 'write_text', fail_export)
    with pytest.raises(OSError, match='injected export failure'):
        s.main()
    assert len(instances) == 1
    assert np.array_equal(instances[0]._velocities, np.zeros((2, 8)))
    assert instances[0]._errors == {}
