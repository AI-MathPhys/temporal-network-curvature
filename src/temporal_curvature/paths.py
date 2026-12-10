"""Configurable repository, data, atlas, and working-directory paths.

All paths resolve relative to the repository root by default and can be
overridden via environment variables (no machine-specific hardcoded paths):

- ``TNC_REPO_ROOT``      : root of the cloned repository
- ``TNC_DATA_DIR``       : derived source-data directory (default: ``<repo>/data``)
- ``TNC_ATLAS_DIR``      : extracted Temporal Network Atlas directory (default: ``<repo>/atlas_cache``)
- ``TNC_STROEYMEYT_DIR`` : extracted Stroeymeyt et al. (2018) archive (default: ``<repo>/atlas_cache/stroeymeyt2018``)
- ``TNC_WORK_DIR``       : scratch/output working directory (default: ``<repo>/output``)
"""
from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path


def _find_repo_root() -> Path:
    env_root = os.environ.get("TNC_REPO_ROOT")
    if env_root:
        return Path(env_root).expanduser().resolve()
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "pyproject.toml").exists() and (parent / "data").exists():
            return parent
    return Path.cwd().resolve()


@dataclass(frozen=True)
class RepoPaths:
    repo_root: Path
    data_dir: Path
    atlas_dir: Path
    stroeymeyt_dir: Path
    work_dir: Path
    figures_dir: Path
    output_figures_dir: Path


def get_paths() -> RepoPaths:
    root = _find_repo_root()
    data_dir = Path(os.environ.get("TNC_DATA_DIR", str(root / "data"))).expanduser().resolve()
    atlas_dir = Path(os.environ.get("TNC_ATLAS_DIR", str(root / "atlas_cache"))).expanduser().resolve()
    stroeymeyt_dir = Path(
        os.environ.get("TNC_STROEYMEYT_DIR", str(atlas_dir / "stroeymeyt2018"))
    ).expanduser().resolve()
    work_dir = Path(os.environ.get("TNC_WORK_DIR", str(root / "output"))).expanduser().resolve()
    return RepoPaths(
        repo_root=root,
        data_dir=data_dir,
        atlas_dir=atlas_dir,
        stroeymeyt_dir=stroeymeyt_dir,
        work_dir=work_dir,
        figures_dir=root / "figures",
        output_figures_dir=work_dir / "figures",
    )
