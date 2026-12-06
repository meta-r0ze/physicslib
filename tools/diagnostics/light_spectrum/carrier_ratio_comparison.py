#!/usr/bin/env python3
"""Carrier-ratio and Koide inverse comparisons; no src input or prediction."""
import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
from light_spectrum_comparison import coefficients, invert, masses, decimal


def load_export(path):
    text = path.read_text()
    if '== lean: OK ' not in text or '== lean: FAILED ' in text or 'error(' in text or 'error:' in text:
        raise ValueError('expected a successful Lean export log')
    records = [line.split('LIGHT_SPECTRUM_INPUT ', 1)[1] for line in text.splitlines()
               if line.startswith('LIGHT_SPECTRUM_INPUT ')]
    if len(records) != 1:
        raise ValueError('expected one Lean-exported invariant record')
    raw = json.loads(records[0])
    if raw['schema'] != 'pm.light-spectrum.inverse.v1':
        raise ValueError('unexpected export schema')
    return raw


def comparison(raw, mz):
    data = dict(raw)
    for key in ('plus_trace', 'plus_product', 'reverse_trace', 'reverse_product_sq'):
        data[key] = coefficients(raw[key])
    def ref(k):
        return tuple(Fraction(raw[k][x]) for x in ('value', 'uncertainty'))
    me = Fraction(raw['electron_mev'])
    mu, emu = ref('muon_ratio')
    tau, etau = ref('tau_ratio')
    headline = {'e': (me, Fraction(0)), 'mu': (mu*me, emu*me), 'tau': (tau*me, etau*me),
                **{p: ref(k) for p,k in [('s','strange_mev'), ('b','bottom_mev'),
                                         ('c','charm_mev'), ('t','top_mev')]}}
    running = {k: tuple(map(Fraction, pair)) for k, pair in mz['masses'].items()}
    conventions = [('PDG headline', headline), ('common M_Z Full SM', running)]
    lines = ['# Carrier ratio and Koide comparisons', '',
             'Comparison only. The first-order model has an exact zero eigenvalue and free carrier',
             'ratio. These inverse fits select neither that ratio nor a first-generation correction.',
             'The + ratio has reciprocal t branches (`CarrierRatio.reciprocal_spectrum_ratio`);',
             'Economy gives the carrier **magnitude** ratio |K|/k = t^3 (`economy_ratio`).',
             'It is K/k only in the nonnegative-real convention (`economy_real_ratio`).', '',
             '## Scale-robustness check', '',
             '| Convention | Type | Third/second | Forward t | Reversed t | Forward − reversed |',
             '| --- | --- | ---: | ---: | ---: | ---: |']
    fits = {}; brackets = []
    with localcontext() as ctx:
        ctx.prec = 70
        for name, inputs in conventions:
            for species, (second, third) in {'leptons':('mu','tau'), 'down':('s','b'), 'up':('c','t')}.items():
                a, ea = inputs[second]; b, eb = inputs[third]; ratio = b/a
                pair = []
                for rev in (False, True):
                    lo, hi = invert(data, rev, ratio)
                    assert hi-lo < Fraction(1,10**28)
                    t = decimal((lo+hi)/2)
                    small, large = masses(data, rev, t)
                    assert abs(large/small-decimal(ratio)) < Decimal('1e-25')
                    fits[name,species,rev] = (t,small/t**2)
                    pair.append(t)
                    low = invert(data, rev, (b-eb)/(a+ea))[0]
                    high = invert(data, rev, (b+eb)/(a-ea))[1]
                    brackets.append(f'| {name} | {species} | {"reverse" if rev else "+"} | {decimal(low):.6f} | {decimal(high):.6f} |')
                lines.append(f'| {name} | {species} | {decimal(ratio):.9f} | {pair[0]:.9f} | {pair[1]:.9f} | {pair[0]-pair[1]:.9f} |')
        lines += ['', 'Quark headline masses are scheme/scale dependent: s at 2 GeV, c at m_c, b at m_b,',
                  'and a direct-reconstruction top benchmark. Leptons use the frozen mass ratios.',
                  'The common-scale table uses one published Full-SM row for all types, not a mixture',
                  'of EFT and Full-SM masses. Its effective masses are y_f v_F/sqrt(2) at M_Z =',
                  '91.1876 GeV, with fixed v_F = 246 GeV. [Huang and Zhou, Tables 2–3](https://arxiv.org/pdf/2009.04851).',
                  'That publication uses PDG2020-era inputs; the headline inputs are the repository’s',
                  'newer frozen references. This is a convention/input-set robustness diagnostic,',
                  'not a controlled RG evolution of identical inputs or a statistical compatibility test.',
                  '[PDG headline quark conventions](https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf).',
                  'No neutrino hierarchy ratio is supplied, so no neutrino t is inferred.', '',
                  '## Lepton carrier magnitude ratio (+ orientation)', '',
                  '| Convention | t >= 1 | K magnitude / k = t^3 | Reciprocal k / K magnitude |',
                  '| --- | ---: | ---: | ---: |']
        for name,_ in conventions:
            t,_ = fits[name,'leptons',False]
            lines.append(f'| {name} | {t:.9f} | {t**3:.9f} | {1/t**3:.12f} |')
        lines += ['', 'The reciprocal statement is for the forward operator. It does not hold as a',
                  'universal reversed-orientation law (`reverse_reciprocal_invariants_differ`).',
                  'A class/wall-resolved carrier-amplitude readout would distinguish the branches.', '',
                  '## Conditional Koide projection', '',
                  'For R = m_tau/m_mu supplied by the free-t spectrum, set y = sqrt(R) and',
                  'x = sqrt(m_e/m_mu). The GenerationRecord premise (retired EP `KoideSelection`, git history)',
                  'gives Q = 2/3. Then x^2 - 4(1+y)x + 1+y^2-4y = 0.',
                  'The ordered light-electron branch is x = 2(1+y)-sqrt(3(1+4y+y^2)).',
                  'The other quadratic root does not have x^2 < 1. No GenerationRecord selection',
                  'or nonzero first-order electron mass has been derived here.', '',
                  '| Convention | Model R after inverse fit | Koide-implied m_e/m_mu | Reference m_e/m_mu |',
                  '| --- | ---: | ---: | ---: |']
        for name,inputs in conventions:
            t,_ = fits[name,'leptons',False]
            small,large = masses(data,False,t); ratio = large/small; y=ratio.sqrt()
            x=2*(1+y)-(3*(1+4*y+y*y)).sqrt()
            assert 0<x*x<1
            assert abs(x*x-4*(1+y)*x+1+y*y-4*y) < Decimal('1e-60')
            observed=decimal(inputs['e'][0]/inputs['mu'][0])
            lines.append(f'| {name} | {ratio:.9f} | {x*x:.12f} | {observed:.12f} |')
        lines += ['', 'Here the model R was inferred from that same tau/mu input. This conditional Koide',
                  'projection is therefore not an independent prediction of R or the electron mass.', '',
                  '## Shared-flip comparison and separate up flip', '',
                  '| Convention | Observed mu/s | Shared + spectral ratio | Inferred delta_e / delta_d magnitude | Inferred delta_u / delta_d magnitude (+ / reverse) |',
                  '| --- | ---: | ---: | ---: | ---: |']
        for name,inputs in conventions:
            _,ue=fits[name,'leptons',False];_,ud=fits[name,'down',False]
            obs=decimal(inputs['mu'][0]/inputs['s'][0]);common=ue/ud
            de=decimal(inputs['mu'][0])/ue;dd=decimal(inputs['s'][0])/ud
            ups=[]
            for rev in (False,True):
                _,u=fits[name,'up',rev];ups.append((decimal(inputs['c'][0])/u/dd).sqrt())
            lines.append(f'| {name} | {obs:.9f} | {common:.9f} | {(de/dd).sqrt():.9f} | {ups[0]:.9f} / {ups[1]:.9f} |')
        lines += ['', 'These flip comparisons require a common crossing and mass-unit normalization.',
                  'Free type-dependent crossings leave the physical flip ratios undetermined.', '',
                  '## Endpoint sensitivity', '',
                  'Central ± each quoted input error is propagated independently to ratio endpoints.',
                  'These are sensitivity ranges, not confidence intervals; correlations are not used.',
                  'Nine displayed decimals describe solver precision, not input accuracy.', '',
                  '| Convention | Type | Orientation | t lower | t upper |',
                  '| --- | --- | --- | ---: | ---: |']+brackets
    lines += ['', '## Reproduction', '',
              'Use the successful `LightSpectrumInput.lean` export log with this script’s `--input`',
              'argument. The script reconstructs the exact degree-at-most-14 invariant polynomials',
              'from the Lean Values samples, validates five held-out samples, and finds exact',
              'rational sign brackets narrower than 1e-28. It checks reconstructed spectral ratios',
              'and the Koide quadratic. It does not assert uniqueness of the inverse fit.',
              'Frozen common-scale values and provenance are in `mz_running_benchmark.json`.',
              'Measured inputs and inverse-fit outputs stay in the diagnostic/reference layers, never in src.']
    return '\n'.join(lines)+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,required=True)
    parser.add_argument('--mz',type=Path,default=Path(__file__).with_name('mz_running_benchmark.json'))
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    args.output.write_text(comparison(load_export(args.input),json.loads(args.mz.read_text())))


if __name__=='__main__':
    main()
