"""Independent file, trajectory, scheduled-contact and freeze audit; local only."""
import hashlib
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'calibration_v1_3'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    plan = json.loads((OUT / 'calibration_plan.json').read_text())
    frozen = json.loads((OUT / 'frozen_predictions.json').read_text())
    report = json.loads((OUT / 'calibration_report.json').read_text())
    for envelope in (plan, frozen):
        payload = json.dumps(envelope['payload'], sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
        assert hashlib.sha256(payload).hexdigest() == envelope['payload_sha256']
    for filename, key in [('submit_physical_template.py', 'submission_sha256'),
                          ('check_submission_v1_3.py', 'validator_sha256'),
                          ('calibrate_v1_3.py', 'calibration_runner_sha256')]:
        assert sha(ROOT / filename) == plan['payload'][key]
    assert sha(OUT / 'calibration_plan.json') == frozen['payload']['plan_sha256']
    assert sha(OUT / 'calibration_trials.csv') == frozen['payload']['calibration_data_sha256']
    assert not set(plan['payload']['calibration_seeds']) & set(plan['payload']['holdout_seeds'])
    assert not report['readiness_failures'], report['readiness_failures']
    diagnostics, durations, initializations = [], [], []
    checked_files, matching_comparisons, dwell_checks = 0, 0, 0
    trace_hashes = {}
    for stage in ('calibration', 'holdout'):
        rows = json.loads((OUT / f'{stage}_trial_manifest.json').read_text())
        assert len(rows) == (80 if stage == 'calibration' else 40)
        assert len({(r['seed'], r['organization'], r['mechanism']) for r in rows}) == len(rows)
        references = {}
        for row in rows:
            path = ROOT / row['report']
            assert sha(path) == row['report_sha256']
            data = json.loads(path.read_text())
            assert row['valid'] and data['final_velocity_zero']
            assert not data['simulator_errors'] and not data['warnings']
            summary = data['result']
            run = path.parent / path.stem
            assert json.loads((run / (summary['run_id'] + '_summary.json')).read_text()) == summary
            stdout_objects = []
            for line in path.with_suffix('.log').read_text().splitlines():
                try:
                    obj = json.loads(line)
                    if isinstance(obj, dict) and obj.get('run_id'):
                        stdout_objects.append(obj)
                except json.JSONDecodeError:
                    pass
            assert stdout_objects == [summary]
            trajectory_path = run / summary['trajectory_file']
            trace_hashes[str(trajectory_path.relative_to(ROOT))] = sha(trajectory_path)
            with np.load(trajectory_path, allow_pickle=False) as archive:
                trace = {key: archive[key] for key in archive.files}
                assert set(trace) == {'time_s', 'poses', 'controls', 'goals', 'confident'}
                params = summary['parameters']
                dt = params['dt_s']
                info_steps = round(summary['information_duration_s'] / dt)
                total_steps = info_steps + round(summary['navigation_duration_s'] / dt)
                assert trace['poses'].shape == (total_steps + 1, 3, 8)
                assert trace['controls'].shape == (total_steps, 2, 8)
                assert all(np.isfinite(trace[k]).all() for k in trace)
                assert np.allclose(trace['time_s'], np.arange(total_steps + 1) * dt)
                angles = np.arange(8) * 2 * np.pi / 8
                offsets = params['slot_radius_m'] * np.stack((np.cos(angles), np.sin(angles)))
                errors = np.linalg.norm(trace['poses'][-1, :2] - np.array(params['target_center_m'])[:, None] - offsets, axis=0)
                arrivals = trace['confident'][-1] & (errors <= params['arrival_tolerance_m'])
                assert arrivals.tolist() == summary['per_robot_arrived']
                assert np.isclose(arrivals[2:].mean(), summary['uninformed_arrival_fraction'])
                travel = np.linalg.norm(np.diff(trace['poses'][:info_steps + 1, :2], axis=0), axis=1).sum(axis=0)
                assert np.allclose(travel, summary['travel_information_m'])
                matched = {'poses': trace['poses'][:info_steps+1].copy(),
                           'controls': trace['controls'][:info_steps].copy(),
                           'goals': trace['goals'][:info_steps].copy(),
                           'travel': travel, 'raw_episodes': summary['encounters']}
                if row['seed'] in references:
                    ref = references[row['seed']]
                    for field in ('poses', 'controls', 'goals', 'travel'):
                        assert np.array_equal(ref[field], matched[field]), (row['seed'], field)
                    assert ref['raw_episodes'] == matched['raw_episodes']
                    matching_comparisons += 1
                else:
                    references[row['seed']] = matched
                events = summary['exchanges']
                assert summary['tour_completion_s'] is not None and summary['tour_completion_s'] < summary['information_duration_s']
                assert [s['stage'] for s in summary['tour_waypoint_completions']] == list(range(36))
                assert len(summary['tour_contacts']) == 36
                assert len(events) == 12
                assert {(e['epoch'], e['sender']) for e in events} == {(ep, b) for ep in range(6) for b in (0, 1)}
                counts = np.bincount([e['receiver'] for e in events], minlength=8)[2:]
                assert counts.tolist() == summary['per_robot_encounters'][2:]
                assert sorted(counts) == ([0, 0, 0, 0, 6, 6] if row['organization'] == 'persistent' else [2]*6)
                contact_keys = {(e['epoch'], e['i'], e['j'], e['time_s']) for e in summary['tour_contacts']}
                for event in events:
                    assert (event['epoch'], event['sender'], event['receiver'], event['time_s']) in contact_keys
                    assert [event['sender'], event['receiver']] in summary['pairings'][event['epoch']]
                last_cue = {}
                for event in summary['tour_contacts']:
                    start, end = [round(event[k]/dt) for k in ('start_s', 'time_s')]
                    sender, receiver = event['i'], event['j']
                    assert event['time_s'] - event['start_s'] >= params['encounter_min_duration_s'] - 1e-12
                    assert event['epoch'] == event['stage'] // 6 and event['stage'] % 6 < 3
                    distances = np.linalg.norm(trace['poses'][:, :2, sender] - trace['poses'][:, :2, receiver], axis=1)
                    assert np.all(distances[start:end+1] <= params['encounter_radius_m'] + 1e-12)
                    if (sender, receiver) in last_cue:
                        assert np.any(distances[last_cue[sender, receiver]:start+1] >= params['separation_radius_m'])
                    last_cue[sender, receiver] = end
                    dwell_checks += 1
            checked_files += 1
            diagnostics.append(data['trace_checks'])
            durations.append(data['total_steps'] * dt)
            initializations.append(data['initialization_steps'] * dt)
    result = {'protocol': '1.3-pilot', 'frozen_hashes_verified': True, 'checked_trials': checked_files,
              'summary_file_stdout_roundtrips': checked_files, 'matched_four_arm_seed_blocks': 30,
              'identical_information_trajectory_comparisons': matching_comparisons,
              'verified_real_proximity_dwells': dwell_checks, 'all_cue_budgets_correct': True,
              'maximum_initialization_s': max(initializations), 'maximum_total_duration_s': max(durations),
              'all_within_600s': max(durations) <= 600,
              'minimum_collision_centre_separation_m': min(d['minimum_collision_centre_separation_m'] for d in diagnostics),
              'maximum_wheel_rim_speed_m_s': max(d['maximum_wheel_rim_speed_m_s'] for d in diagnostics),
              'all_bodies_inside_arena': all(d['body_inside_arena'] for d in diagnostics),
              'physical_execution_or_file_transfer_tested': False,
              'scope': 'Simulator engineering validation of scheduled virtual cues; not a guarantee of physical performance.'}
    (OUT / 'trace_manifest.json').write_text(json.dumps(trace_hashes, indent=2))
    (OUT / 'audit_report.json').write_text(json.dumps(result, indent=2))
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.6), constrained_layout=True)
    for ax, stage, title in zip(axes, ('calibration', 'holdout'), ('Calibration: 20 paired seeds', 'Holdout: 10 new paired seeds')):
        for offset, org, color in [(-.16, 'persistent', '#31578a'), (.16, 'rotating', '#ca6c24')]:
            stats = [report[stage]['arms'][org+'__'+m]['arrival_fraction'] for m in ('single_cue', 'uncertain_evidence')]
            means = 100*np.array([s['mean'] for s in stats])
            bounds = 100*np.array([s['bootstrap_95_ci'] for s in stats])
            ax.bar(np.arange(2)+offset, means, .3, label=org.capitalize(), color=color)
            ax.errorbar(np.arange(2)+offset, means, yerr=np.maximum(0, np.stack((means-bounds[:,0], bounds[:,1]-means))), fmt='none', ecolor='#222222', capsize=4)
        ax.set_xticks([0,1], ['Single cue', 'Uncertain evidence'])
        ax.set_ylim(0,100)
        ax.set_ylabel('Initially uninformed robots arriving (%)')
        ax.set_title(title)
        ax.grid(axis='y', alpha=.2)
        ax.set_axisbelow(True)
    axes[0].legend(frameon=False)
    fig.suptitle('Robotarium 1.3: matched motion and 12 scheduled cues\nLocal simulator only; 95% seed-bootstrap intervals', fontsize=12)
    fig.savefig(OUT/'arrival_calibration.png', dpi=180)
    plt.close(fig)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
