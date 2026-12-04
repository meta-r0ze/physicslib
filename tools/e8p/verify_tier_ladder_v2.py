#!/usr/bin/env python3
"""Verify v2 and permanent v1 records at the v2 commit; never compare live values."""
from pathlib import Path
import hashlib
import json
import subprocess

repo = Path(__file__).resolve().parents[2]
commit = 'ff95d5b'
manifest = json.loads((repo / 'tools/e8p/tier_ladder_v2_freeze.json').read_text())

def recorded(path):
    return subprocess.check_output(['git', 'show', f'{commit}:{path}'], cwd=repo)

actual = set(subprocess.check_output(
    ['git', 'ls-tree', '-r', '--name-only', commit, '--', 'src'], cwd=repo, text=True).splitlines())
assert actual == set(manifest['sources']), 'Recorded source set differs from v2 manifest.'
for path, digest in {**manifest['sources'], **manifest['v1Permanent']}.items():
    assert hashlib.sha256(recorded(path)).hexdigest() == digest, 'Frozen file mismatch: ' + path
assert hashlib.sha256(recorded('SCOPE.md')).hexdigest() == manifest['scopeSHA256'], 'Recorded premise mismatch.'
a = recorded('tools/e8p/E8PConstants/PMElementaryParticles/TierLadderPredictions.lean').decode()
b = recorded('tools/e8p/E8PConstants/PMElementaryParticles/TierLadderPredictionsV2.lean').decode()

def reference_block(source):
    marker = '/-- The only official comparison entry point'
    end = source.index(marker) if marker in source else source.index('private def fl')
    return source[source.index('private def electronMeV'):end].strip()

assert reference_block(a) == reference_block(b), 'Recorded v2 reference block differs from permanent v1.'
print(f'V2 source/premise lock verified at {commit}; permanent v1 artifacts and references unchanged.')
