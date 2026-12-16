"""Local capability inventory; no network calls, tokens, keys or config values printed."""
from __future__ import annotations

import argparse
import importlib.metadata
import json
import os
import platform
import shutil
from pathlib import Path


def inventory() -> dict:
    try:
        sdk = importlib.metadata.version('fabrictestbed-extensions')
    except importlib.metadata.PackageNotFoundError:
        sdk = None
    config = Path(os.environ.get('FABRIC_RC', str(Path.home() / 'work/fabric_config/fabric_rc'))).expanduser()
    required = ('FABRIC_PROJECT_ID', 'FABRIC_BASTION_USERNAME', 'FABRIC_BASTION_HOST',
                'FABRIC_TOKEN_LOCATION', 'FABRIC_BASTION_KEY_LOCATION',
                'FABRIC_SLICE_PRIVATE_KEY_FILE', 'FABRIC_SLICE_PUBLIC_KEY_FILE')
    configured = {key: bool(os.environ.get(key)) for key in required}
    present = {key: bool(os.environ.get(key)) and Path(os.environ[key]).expanduser().is_file()
               for key in required if key.endswith(('LOCATION', '_FILE'))}
    return {
        'scope': 'local_inventory_only_no_authentication_attempt',
        'python': platform.python_version(), 'platform': platform.system(),
        'fablib_version': sdk, 'go_on_path': shutil.which('go') is not None,
        'ssh_on_path': shutil.which('ssh') is not None,
        'default_or_explicit_fabric_rc_exists': config.is_file(),
        'environment_variable_presence': configured,
        'environment_referenced_file_presence': present,
        'account_approval': 'not_verified', 'project_membership': 'not_verified',
        'token_validity': 'not_verified', 'ssh_access': 'not_verified',
        'site_availability': 'not_verified',
        'note': 'A config file may supply missing environment values; contents deliberately not read. Use FABRIC JupyterHub configuration and an authenticated SDK check next.',
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    result = json.dumps(inventory(), indent=2) + '\n'
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(result, encoding='utf-8')
    print(result)


if __name__ == '__main__':
    main()
