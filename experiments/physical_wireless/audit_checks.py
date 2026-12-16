"""Offline readiness checks only; no connections, reservations or experiments."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.physical_wireless.collect_logs import parse_oml_power_file, parse_serial_aggregator_log
from experiments.physical_wireless.characterize_links import parse_iotlab_radio_csv

root = Path(__file__).parent
_temp = TemporaryDirectory()
fixtures = Path(_temp.name)

# IoT-LAB's documented eight-column layout: OML time, stream, sequence,
# timestamp seconds, timestamp microseconds, power, voltage, current.
power = fixtures / 'known_power.oml'
power.write_text('protocol: 4\ncontent: text\n\n'
                 '0.0 1 1 1700000000 100000 0.05 3.3 0.0151515\n'
                 '1.0 1 2 1700000001 100000 0.05 3.3 0.0151515\n')
parsed = parse_oml_power_file(power)
print(json.dumps({'check': 'OML known 0.05 W for one second', 'expected_energy_j': 0.05,
                  'actual': parsed, 'passed': abs(parsed['energy_j'] - 0.05) < 1e-6}))

radio = fixtures / 'physical_node_ids.csv'
radio.write_text('sender_id,receiver_id,tx_packets,rx_packets\n21,23,100,80\n')
try:
    parse_iotlab_radio_csv(radio, 16)
    print(json.dumps({'check': 'physical node ID mapping', 'result': 'accepted'}))
except IndexError as exc:
    print(json.dumps({'check': 'physical node ID mapping', 'result': type(exc).__name__,
                      'detail': str(exc)}))

serial = fixtures / 'telemetry.log'
serial.write_text('1700000000;m3-21;EVT,1,21,1,0,21,21,23,0,1,0,0,0,0,10\n'
                  '1700000000;m3-23;EVT,1,23,2,0,21,21,23,0,1,0,-60,100,0,20\n')
events = parse_serial_aggregator_log(serial, condition='audit', run_id='offline_fixture')
print(json.dumps({'check': 'serial EVT format ingestion', 'events': len(events),
                  'types': [e.event_type for e in events],
                  'passed': len(events) == 2 and [e.event_type for e in events] == ['attempt', 'delivery']}))

calibration = json.loads((root / 'results/link_characterization.json').read_text())
print(json.dumps({'check': 'committed calibration provenance', 'mode': calibration['mode']}))
