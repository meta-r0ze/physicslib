#!/usr/bin/env python3
"""Verify the pre-comparison source freeze; never changes sources or predictions."""
from pathlib import Path
import hashlib
import json
import sys

repo = Path(__file__).resolve().parents[2]
manifest_path = repo / 'tools/e8p/tier_ladder_source_freeze.json'
if not manifest_path.exists():
    sys.exit('Tier Ladder source freeze is missing.')
manifest = json.loads(manifest_path.read_text())
actual_paths = {str(p.relative_to(repo)) for p in (repo / 'src').rglob('*') if p.is_file()}
expected_paths = set(manifest['sources'])
changed = sorted(actual_paths ^ expected_paths)
for name, expected in manifest['sources'].items():
    p = repo / name
    if p.exists() and hashlib.sha256(p.read_bytes()).hexdigest() != expected:
        changed.append(name)
if hashlib.sha256((repo / 'SCOPE.md').read_bytes()).hexdigest() != manifest['scopeSHA256']:
    changed.append('SCOPE.md')
if changed:
    sys.exit('Frozen source mismatch: ' + ', '.join(changed[:15]))
print('Tier Ladder source freeze verified: ' + str(len(expected_paths)) + ' files.')
