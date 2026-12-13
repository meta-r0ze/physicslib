#!/usr/bin/env python3
"""Fast-check exact current Values exports without building the node-machine cache."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


def compose(repo):
    paths = ['src/E8Action/LightSpectrum.lean', 'src/ParticleSubstrate/Values.lean',
             'tools/diagnostics/light_spectrum/LightSpectrumInput.lean']
    sources = {p: (repo/p).read_text() for p in paths}
    marker = '/-- Computable one-type invariants for comparison tools.'
    values = sources[paths[1]]
    if values.count(marker) != 1 or not values.rstrip().endswith('end ParticleSubstrate.Values'):
        raise ValueError('Values export section changed; review source composition')
    # Copy the canonical section, including its degree proof and namespace end.
    tail = 'namespace ParticleSubstrate.Values\n' + values[values.index(marker):]
    light = sources[paths[0]]
    export = sources[paths[2]]
    imports = list(dict.fromkeys(
        line for text in (light, export) for line in text.splitlines()
        if line.startswith('import ') and line != 'import ParticleSubstrate.Values'))
    imports.append('import Mathlib.Tactic.ComputeDegree')
    body = '\n'.join(line for line in light.splitlines() if not line.startswith('import '))
    tool = '\n'.join(line for line in export.splitlines() if not line.startswith('import '))
    text = '\n'.join(imports) + '\n' + body + '\n' + tail + '\n' + tool + '\n'
    provenance = '\n'.join(f'{p}: {hashlib.sha256(s.encode()).hexdigest()}'
                           for p,s in sources.items())
    return text, provenance


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True, help='successful Lean export log')
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    source, hashes = compose(repo)
    with tempfile.TemporaryDirectory(prefix='pm-light-values-') as directory:
        path = Path(directory)/'LightValuesExport.lean'
        path.write_text(source)
        run = subprocess.run([str(repo/'build.sh'), 'lean', str(path)], cwd=repo,
                             env={**os.environ,'LEAN_JOBS':'1'}, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    args.output.write_text('Exact-source export SHA256\n'+hashes+'\n'+run.stdout)
    if run.returncode or '== lean: OK ' not in run.stdout:
        raise SystemExit(f'Lean export failed; see {args.output}')
    print(f'Exact current Values export checked: {args.output}')


if __name__ == '__main__':
    main()
