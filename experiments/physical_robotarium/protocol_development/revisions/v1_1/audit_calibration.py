"""Read-only audit and figure generation for completed local calibration."""
import hashlib
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'calibration_v1_1'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    plan = json.loads((OUT / 'calibration_plan.json').read_text())
    frozen = json.loads((OUT / 'frozen_predictions.json').read_text())
    report = json.loads((OUT / 'calibration_report.json').read_text())
    for envelope in (plan, frozen):
        canonical = json.dumps(envelope['payload'], sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
        assert hashlib.sha256(canonical).hexdigest() == envelope['payload_sha256']
    assert sha(ROOT / 'submit_physical_template.py') == plan['payload']['submission_sha256']
    assert sha(ROOT / 'check_submission.py') == plan['payload']['validator_sha256']
    assert sha(ROOT / 'calibrate.py') == plan['payload']['calibration_runner_sha256']
    assert sha(OUT / 'calibration_plan.json') == frozen['payload']['plan_sha256']
    assert sha(OUT / 'calibration_trials.csv') == frozen['payload']['calibration_data_sha256']
    assert not set(plan['payload']['calibration_seeds']) & set(plan['payload']['holdout_seeds'])
    diagnostics = []
    paired_checks = 0
    file_checks = 0
    zero_encounter_trials = 0
    over_duration = []
    invalid_trials = []
    for stage in ('calibration', 'holdout'):
        rows = json.loads((OUT / f'{stage}_trial_manifest.json').read_text())
        assert len(rows) == (80 if stage == 'calibration' else 40)
        assert len({(r['seed'], r['organization'], r['mechanism']) for r in rows}) == len(rows)
        arrays = {}
        for row in rows:
            path = ROOT / row['report']
            if not row['valid']:
                invalid_trials.append(row)
                if path.exists():
                    assert sha(path) == row['report_sha256']
                else:
                    assert row['report_sha256'] is None
                continue
            assert sha(path) == row['report_sha256']
            data = json.loads(path.read_text())
            assert row['valid'] and data['final_velocity_zero']
            assert not data['simulator_errors'] and not data['warnings']
            summary = data['result']
            run = path.parent / path.stem
            assert json.loads((run / (summary['run_id'] + '_summary.json')).read_text()) == summary
            # The result is also recoverable from an individual stdout line.
            stdout_objects = []
            for line in path.with_suffix('.log').read_text().splitlines():
                try:
                    obj = json.loads(line)
                    if isinstance(obj, dict) and obj.get('run_id'):
                        stdout_objects.append(obj)
                except json.JSONDecodeError:
                    pass
            assert stdout_objects == [summary]
            with np.load(run / summary['trajectory_file'], allow_pickle=False) as trace:
                assert set(trace.files) == {'time_s', 'poses', 'controls', 'goals', 'confident'}
                assert trace['poses'].shape == (3274, 3, 8)
                assert trace['controls'].shape == (3273, 2, 8)
                assert np.isclose(trace['time_s'][-1], 108.009)
                params = summary['parameters']
                angles = np.arange(8) * 2 * np.pi / 8
                offsets = params['slot_radius_m'] * np.stack((np.cos(angles), np.sin(angles)))
                errors = np.linalg.norm(trace['poses'][-1, :2] - np.array(params['target_center_m'])[:, None] - offsets, axis=0)
                arrivals = trace['confident'][-1] & (errors <= params['arrival_tolerance_m'])
                assert arrivals.tolist() == summary['per_robot_arrived']
                assert np.isclose(arrivals[2:].mean(), summary['uninformed_arrival_fraction'])
                arrays[row['seed'], row['organization'], row['mechanism']] = trace['poses'][:2183].copy()
            file_checks += 1
            zero_encounter_trials += summary['n_beacon_encounters'] == 0
            if data['total_steps'] * .033 > 240:
                over_duration.append({'stage': stage, 'seed': row['seed'],
                                      'organization': row['organization'], 'mechanism': row['mechanism'],
                                      'initialization_duration_s': data['initialization_steps'] * .033,
                                      'total_duration_s': data['total_steps'] * .033})
            diagnostics.append(data['trace_checks'])
        for seed in {r['seed'] for r in rows}:
            for organization in ('persistent', 'rotating'):
                if any((seed, organization, m) not in arrays for m in ('single_cue', 'uncertain_evidence')):
                    continue
                assert np.array_equal(arrays[seed, organization, 'single_cue'],
                                      arrays[seed, organization, 'uncertain_evidence'])
                paired_checks += 1
    audit = {
        'submission_sha256': sha(ROOT / 'submit_physical_template.py'),
        'frozen_hashes_verified': True, 'checked_trials': file_checks,
        'invalid_trials_retained': invalid_trials,
        'summary_file_stdout_roundtrips': file_checks,
        'identical_information_trajectories_across_mechanisms': paired_checks,
        'zero_encounter_trials_retained': zero_encounter_trials,
        'minimum_collision_centre_separation_m': min(d['minimum_collision_centre_separation_m'] for d in diagnostics),
        'maximum_wheel_rim_speed_m_s': max(d['maximum_wheel_rim_speed_m_s'] for d in diagnostics),
        'all_bodies_inside_arena': all(d['body_inside_arena'] for d in diagnostics),
        'maximum_total_duration_s': report['maximum_duration_s'],
        'trials_exceeding_portal_estimate': over_duration,
        'ready_for_physical_submission': False,
        'physical_file_transfer_tested': False,
    }
    (OUT / 'audit_report.json').write_text(json.dumps(audit, indent=2))
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.6), constrained_layout=True)
    colors = {'persistent': '#31578a', 'rotating': '#ca6c24'}
    for ax, stage, title in zip(axes, ('calibration', 'holdout'), ('Calibration: 20 paired seeds', 'Independent holdout: 10 paired seeds')):
        for offset, organization in ((-.16, 'persistent'), (.16, 'rotating')):
            estimates = [report[stage]['arms'][organization + '__' + m]['arrival_fraction']
                         for m in ('single_cue', 'uncertain_evidence')]
            means = np.array([s['mean'] for s in estimates]) * 100
            bounds = np.array([s['bootstrap_95_ci'] for s in estimates]) * 100
            ax.bar(np.arange(2) + offset, means, .3, color=colors[organization], label=organization.capitalize())
            ax.errorbar(np.arange(2) + offset, means, yerr=np.stack((means - bounds[:, 0], bounds[:, 1] - means)),
                        fmt='none', ecolor='#222222', capsize=4)
        ax.set_xticks([0, 1], ['Single cue', 'Uncertain evidence'])
        ax.set_ylim(0, 60)
        ax.set_ylabel('Initially uninformed robots arriving (%)')
        ax.set_title(title)
        ax.grid(axis='y', alpha=.2)
        ax.set_axisbelow(True)
    axes[0].legend(frameon=False)
    fig.suptitle('Corrected Robotarium controller: local simulator only\n95% seed-bootstrap intervals; no controller tuning', fontsize=12)
    fig.savefig(OUT / 'arrival_calibration.png', dpi=180)
    plt.close(fig)
    print(json.dumps(audit, indent=2))


if __name__ == '__main__':
    main()
