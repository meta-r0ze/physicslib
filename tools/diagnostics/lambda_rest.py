#!/usr/bin/env python3
"""Compare the Lambda template with the existing nucleon-anchored spin account.

Read certified MeV enclosures from Lean, and the reference from e8p's experimental
registry. Do not reconstruct a mass formula, fit a rest, or change a reported value.
The spin-step account retains supplied nucleon rest rows; inheriting them is not
an independently derived Lambda interface law. A residual is a diagnostic target,
never a coefficient. Run: python3 tools/diagnostics/lambda_rest.py
"""
from decimal import Decimal, localcontext
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cycle_carrier_phase import ROOT, declaration


def enclosure(path, name):
    block, source = declaration(path, name)
    header = block.split(':=', 1)[0]
    values = re.findall(r'(?<![\w.])\d+\.\d+', header)
    if len(values) != 2:
        raise ValueError(f'expected two certified endpoints: {source}')
    lo, hi = map(Decimal, values)
    if not lo < hi:
        raise ValueError(f'invalid enclosure: {source}')
    return (lo, hi), source


def main():
    template, source_template = enclosure('src/HadronConstants/HadronTemplate.lean', 'lambda0_template_mev')
    anchored, source_anchored = enclosure('src/HadronConstants/SpinFlip.lean', 'lambda_from_nucleon_mev')
    shift, source_shift = enclosure('src/HadronConstants/SpinFlip.lean', 'lambda_inherited_rest_mev')
    reference_path = 'tools/e8p/E8PConstants/Experimental.lean'
    matches = re.findall(r'^\s*\| \.lambda0MeV => \[⟨([\d.]+), ([\d.]+), "([^"]+)"',
                         (ROOT/reference_path).read_text(), re.M)
    if len(matches) != 1:
        raise ValueError('expected one Lambda experimental reference')
    mass, uncertainty = map(Decimal, matches[0][:2])
    assert uncertainty > 0
    print('Lambda diagnostic only: no correction selected and no e8p value changed.')
    print(f'Reference: {mass} +/- {uncertainty} MeV ({matches[0][2]})')
    for name, (lo, hi), source in [('Hold + covering template', template, source_template),
                                  ('Existing nucleon-anchored spin account', anchored, source_anchored)]:
        midpoint = (lo+hi)/2
        print(f'{name}: ({lo}, {hi}) MeV; midpoint pull {(midpoint-mass)/uncertainty:+.3f}')
        print(f'  reference minus account: ({mass-hi}, {mass-lo}) MeV')
        print(f'  {source}')
    print(f'Inherited mean nucleon rest: ({shift[0]}, {shift[1]}) MeV ({source_shift})')
    assert anchored[0] > template[1]
    assert anchored[1] < mass-uncertainty
    print('Spin cancellation alone does not close the discrepancy.')
    print('Missing: the uds reference/boundary/binding execution, including content and EM response.')


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 40
        main()
