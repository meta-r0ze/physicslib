#!/usr/bin/env python3
"""Forward ledger residual targets from frozen certified e8p bounds; no fit."""
import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path

SCHEMA = 'pm.ledger-residual-targets.v1'


def load_input(path):
    text = path.read_text()
    if text.lstrip().startswith('{'):
        raw = json.loads(text)
    else:
        if '== lean: OK ' not in text or '== lean: FAILED ' in text or 'error:' in text or 'error(' in text:
            raise ValueError('expected a successful fast Lean export log')
        records = [s.split('LEDGER_RESIDUAL_INPUT ', 1)[1] for s in text.splitlines()
                   if s.startswith('LEDGER_RESIDUAL_INPUT ')]
        if len(records) != 1:
            raise ValueError('expected exactly one ledger export record')
        raw = json.loads(records[0])
    if raw.get('schema') != SCHEMA:
        raise ValueError('unexpected input schema')
    expected = {'muon', 'tau', 'up', 'down', 'strange', 'charm', 'bottom', 'top'}
    if len(raw['rows']) != 8 or {r['particle'] for r in raw['rows']} != expected:
        raise ValueError('expected eight non-unit fermion references, without duplicates')
    return raw


def interval(raw):
    lo, hi = Q(raw['low']), Q(raw['high'])
    if lo > hi:
        raise ValueError('reversed model enclosure')
    return lo, hi


def normalized(lo, hi, scale):
    a, b = scale
    if a <= 0 or b < a:
        raise ValueError('normalization must have a positive enclosure')
    candidates = [x / y for x in (lo, hi) for y in (a, b)]
    return min(candidates), max(candidates)


def fmt(x, digits=6):
    with localcontext() as ctx:
        ctx.prec = 45
        d = Decimal(x.numerator) / Decimal(x.denominator)
        return f'{d:.{digits}g}'


def compute(raw):
    me = Q(raw['electron_mev'])
    if me <= 0:
        raise ValueError('electron-unit calibration must be positive')
    scales = {k: interval(raw[k]) for k in ('toll', 'margin', 'alpha')}
    rows = []
    for r in raw['rows']:
        divisor = me if r['unit'] == 'MeV' else Q(1)
        if r['unit'] not in ('MeV', 'events'):
            raise ValueError('unknown reference unit')
        lo, hi = (x/divisor for x in interval(r['model']))
        ref = Q(r['reference']['value'])/divisor
        sigma = Q(r['reference']['uncertainty'])/divisor
        if sigma <= 0:
            raise ValueError('non-unit references need a positive quoted uncertainty')
        rlo, rhi = ref-hi, ref-lo
        mid = (rlo+rhi)/2
        item = {'particle':r['particle'], 'residual':mid, 'sigma':sigma,
                'model_halfwidth':(hi-lo)/2, 'interval':(rlo,rhi),
                'citation':r['reference']['citation'], 'normalized':{},
                'outside_one':rlo > sigma or rhi < -sigma,
                'outside_two':rlo > 2*sigma or rhi < -2*sigma}
        for k, scale in scales.items():
            center = (scale[0]+scale[1])/2
            item['normalized'][k] = (mid/center, sigma/center, normalized(rlo,rhi,scale))
        rows.append(item)
    return rows


def report(raw, rows):
    lines = ['# Fermion ledger residual targets', '',
        'Forward comparison only. Residual = frozen data minus declared ledger, in electron-event units.',
        'No coefficient, sign, mass or rate is fitted or sent to src. These are targets for a later execution derivation.', '',
        'The model column is a certified enclosure: midpoint display is not extra model precision.',
        'Quoted data uncertainties are separate from model half-widths. The electron mass calibration is held fixed.',
        'Quark references are scheme- and scale-dependent frozen PDG 2024 inputs; these standardized differences are not a likelihood analysis.', '',
        '| Particle | Residual (events) | Data uncertainty | Model half-width | Residual / Toll ± data error | Residual / Margin ± data error | Residual / alpha ± data error |',
        '| --- | ---: | ---: | ---: | ---: | ---: | ---: |',
        '| electron | 0 | unit convention | 0 | 0 | 0 | 0 |']
    for r in rows:
        vals = [f'{fmt(r["normalized"][k][0])} ± {fmt(r["normalized"][k][1])}'
                for k in ('toll','margin','alpha')]
        lines.append('| '+r['particle']+' | '+fmt(r['residual'])+' | '+fmt(r['sigma'])+' | '+
                     fmt(r['model_halfwidth'])+' | '+' | '.join(vals)+' |')
    lines += ['', 'The electron row is the defining unit, not an independent prediction.', '',
        '## Uncertainty thresholds', '',
        'No hidden threshold is used: the next table displays both one and two quoted data uncertainties.',
        '“Outside” requires the entire certified model interval to lie strictly outside the corresponding data interval.', '',
        '| Particle | Residual / data uncertainty (model interval) | Outside 1 error? | Strictly outside 2 errors? | Citation key |',
        '| --- | ---: | --- | --- | --- |']
    for r in rows:
        lo, hi = (x/r['sigma'] for x in r['interval'])
        lines.append(f'| {r["particle"]} | [{fmt(lo)}, {fmt(hi)}] | {r["outside_one"]} | {r["outside_two"]} | {r["citation"]} |')
    outside = ', '.join(r['particle'] for r in rows if r['outside_two']) or 'none'
    tau = next(r for r in rows if r['particle'] == 'tau')
    tau_boundary = tau['interval'][0] == tau['interval'][1] and abs(tau['residual']) == 2*tau['sigma']
    threshold_note = ('The tau ratio is exactly at the two-error boundary; ' if tau_boundary else '')
    threshold_note += 'The table distinguishes closed two-error intervals from one-error intervals; these are quoted-input comparisons, not a significance selection.'
    lines += ['', f'With these frozen references, strictly beyond two quoted uncertainties: **{outside}**.',
        threshold_note, '',
        '## Muon: one-Toll target', '']
    mu = next(r for r in rows if r['particle'] == 'muon')
    x, sx, model_range = mu['normalized']['toll']
    lines += [f'The input gives **{fmt(x,4)} ± {fmt(sx,4)} Toll terms**, with a separate model-enclosure range',
        f'[{fmt(model_range[0],6)}, {fmt(model_range[1],6)}] before adding the data uncertainty.',
        'This is compatible with one Toll event. The frequently quoted rough 0.96 ± 0.39 is not the exact central result of this frozen export.',
        'Neither compatibility nor the choice of comparison unit derives a Toll event or the physical baseline.', '',
        '## Reproducibility', '',
        '`LedgerInput.lean` exports e8p Catalog bounds and frozen Experimental references; the catalog names their Values certificates.',
        'The accompanying input JSON is the exact rational export. All arithmetic and interval endpoints in this script use Fraction.',
        'No measured value or residual is added to src.']
    return '\n'.join(lines)+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--snapshot', type=Path)
    args = parser.parse_args()
    raw = load_input(args.input)
    rows = compute(raw)
    args.output.write_text(report(raw,rows))
    if args.snapshot:
        args.snapshot.write_text(json.dumps(raw,indent=2,sort_keys=True)+'\n')
    print('Wrote forward residual targets; no parameters fitted.')


if __name__ == '__main__':
    main()
