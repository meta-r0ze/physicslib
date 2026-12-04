#!/usr/bin/env python3
"""Verify the permanent v1 manifest against its recorded commit, not live sources."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

repo = Path(__file__).resolve().parents[2]
commit = 'c0ff3d3'
manifest_path = repo / 'tools/e8p/tier_ladder_source_freeze.json'
if not manifest_path.exists():
    sys.exit('Tier Ladder source freeze is missing.')
manifest = json.loads(manifest_path.read_text())

def recorded(path):
    return subprocess.check_output(['git', 'show', f'{commit}:{path}'], cwd=repo)

actual_paths = set(subprocess.check_output(
    ['git', 'ls-tree', '-r', '--name-only', commit, '--', 'src'], cwd=repo, text=True).splitlines())
expected_paths = set(manifest['sources'])
changed = sorted(actual_paths ^ expected_paths)
for name, expected in manifest['sources'].items():
    if name in actual_paths and hashlib.sha256(recorded(name)).hexdigest() != expected:
        changed.append(name)
if hashlib.sha256(recorded('SCOPE.md')).hexdigest() != manifest['scopeSHA256']:
    changed.append('SCOPE.md')
if changed:
    sys.exit('Frozen source mismatch at ' + commit + ': ' + ', '.join(changed[:15]))
print(f'Tier Ladder source freeze verified at {commit}: {len(expected_paths)} files.')
