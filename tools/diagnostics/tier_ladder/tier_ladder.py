#!/usr/bin/env python3
"""Forward Tier Ladder comparison from canonical invariants and frozen data."""
import argparse
import json
from fractions import Fraction as Q
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from pathlib import Path


def fmt(x):
    with localcontext() as ctx:
        ctx.prec = 30
        return f'{Decimal(x.numerator)/Decimal(x.denominator):.9g}'


def bound(x, upper=False):
    with localcontext() as ctx:
        ctx.prec = 40
        d = Decimal(x.numerator)/Decimal(x.denominator)
        quantum = Decimal(1).scaleb(d.adjusted()-8)
        return str(d.quantize(quantum, rounding=ROUND_CEILING if upper else ROUND_FLOOR))


def load(path):
    text = path.read_text()
    if text.lstrip().startswith('{'):
        raw = json.loads(text)
    else:
        if '== lean: OK ' not in text or '== lean: FAILED ' in text or 'error:' in text:
            raise ValueError('expected a successful fast Lean export')
        lines = [s[len('TIER_LADDER_INPUT '):] for s in text.splitlines()
                 if s.startswith('TIER_LADDER_INPUT ')]
        if len(lines) != 1:
            raise ValueError('expected exactly one input record')
        raw = json.loads(lines[0])
    if raw['schema'] != 'pm.tier-ladder-comparison.v1':
        raise ValueError('unexpected schema')
    expected = {'muon','tau','up','down','strange','charm','bottom','top'}
    if len(raw['rows']) != 8 or {r['particle'] for r in raw['rows']} != expected:
        raise ValueError('expected eight distinct non-unit particles')
    return raw


def report(raw):
    n, sigma, chi, d, rm = (raw[k] for k in ('period','directions','boundary','anchors','resolution'))
    if any(not isinstance(x,int) or x <= 0 for x in (n,sigma,chi,d,rm)) or rm <= 1:
        raise ValueError('positive canonical invariants and resolution >1 required')
    eta = Q(rm-1,rm)
    me = Q(raw['electron_mev'])
    if me <= 0:
        raise ValueError('positive electron calibration required')
    if sigma <= chi:
        raise ValueError('positive charm colour dilution required')
    # These are the declared leading targets, not corrected ledgers or fits.
    spec = {'muon':(1,Q(sigma),n),'tau':(2,Q(chi),n*n),
            'up':(0,Q(d)/eta,1),'down':(0,Q(d)/eta,1),
            'strange':(1,Q(d)/eta,n),'charm':(2,Q(d)/(eta*(sigma-chi)),n*n),
            'bottom':(2,Q(d)/eta,n*n),'top':(3,Q(d),n**3)}
    lines = ['# Tier Ladder: leading Capacity comparisons','',
        'Forward comparisons only; no fitting, correction derivation or selected particle/key identification.',
        'The held-cone Capacity reading is the named F2 TierLadder premise. Canonical ledger values are unchanged.',
        'Ledger enclosures are rounded outwards; ratios and uncertainties are rounded display values.',
        'Data are frozen e8p references. Electron calibration is held fixed; quark data depend on scheme and scale.',
        'Leading multiplicities are supplied identifications, including eta overhead and charm colour dilution.',
        'The top row uses the LEGACY cubic target; it is not either tier-3 lattice cone.','',
        '| Particle | Tier | Multiplicity | Cone count / legacy target | Leading (events) | Ledger enclosure (events) | Data / leading ± data error | Citation |',
        '| --- | ---: | ---: | ---: | ---: | --- | --- | --- |',
        '| electron | 0 | 1 | 1 | 1 | [1, 1] | 1 (defining unit) | unit convention |']
    by_name = {}
    for r in raw['rows']:
        tier,mult,count = spec[r['particle']]
        leading = mult*count
        if r['unit'] not in ('events','MeV'):
            raise ValueError('unknown unit')
        divisor = me if r['unit']=='MeV' else Q(1)
        lo,hi = (Q(r['model'][k])/divisor for k in ('low','high'))
        if lo > hi:
            raise ValueError('reversed ledger enclosure')
        value,err = (Q(r['reference'][k])/divisor for k in ('value','uncertainty'))
        if err <= 0:
            raise ValueError('positive data uncertainty required')
        by_name[r['particle']] = (value,err)
        lines.append(f'| {r["particle"]} | {tier} | {fmt(mult)} | {count} | {fmt(leading)} | [{bound(lo)}, {bound(hi,True)}] | {fmt(value/leading)} ± {fmt(err/leading)} | {r["reference"]["citation"]} |')
    diamond = Q(2*n**3+n,3)
    box = Q(4*n**3-n,3)
    value,err = by_name['top']
    lines += ['', '## Tier 3 mismatch','',
        f'L1 cone = {diamond}; box cone = {box}; cubic legacy target = {n**3}.',
        'With the same D anchor multiplicity, compare the two actual cones separately:', '',
        '| Shape | D × cone (events) | Top data / leading ± data error |',
        '| --- | ---: | --- |']
    for name,count in [('L1 diamond',diamond),('L-infinity box',box)]:
        leading = d*count
        lines.append(f'| {name} | {fmt(leading)} | {fmt(value/leading)} ± {fmt(err/leading)} |')
    lines += ['', 'These ratios are comparison diagnostics, not premises. No norm, multiplicity or correction is selected by proximity to data.',
        'Geometry formulas are proved in PersistencePremises.CausalCones; conditional leading equalities and the top mismatch are in TierLedger.',
        'The tier pattern and key ordering do not derive physical occupation or the massEvents bridge.','']
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--snapshot',type=Path)
    args = parser.parse_args()
    raw = load(args.input)
    args.output.write_text(report(raw))
    if args.snapshot:
        args.snapshot.write_text(json.dumps(raw,indent=2,sort_keys=True)+'\n')


if __name__ == '__main__':
    main()
