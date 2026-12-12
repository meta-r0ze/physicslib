#!/usr/bin/env python3
"""Falsification of PM pair-orientation occupancy readings; no fitted parameters.

Run: python3 tools/spin_level_occupancy.py [--json]
PM input formulas mirror RowTemplate, LightPair and Impedance, not PDG quark masses.
Experimental comparisons are frozen from pair_spin_flip.py, spin_scaling_tests.py,
and the 2026-12-12 task (rounded heavy splittings); not a precision data update.
Every candidate is a TESTED READING, not a consequence of the pillars.
"""
import json
import math
import sys

PI = math.pi
DELTA, D, SIGMA, CHI = 43, 4, 5, 2
# Only a unit conversion, canonical SIUnits CODATA 2022 value.
ME = 0.51099895069
TOLL = 167 / 14090240
MARGIN = 1 / 343914
AINV = 43*PI + 2 - 1/167 - 2/43 + TOLL + MARGIN
ALPHA = 1/AINV
LINE = PI*DELTA*ME


def row(provision, legs, carried_legs=0, saving=0):
    return provision - 1 + (legs+carried_legs)*ALPHA/(1-ALPHA) + 1/(7998*provision) - saving


ROWS = {'u': D, 'd': 4*PI-D, 's': row(D*DELTA, D),
        'c': row(DELTA**2 + D*DELTA, D, DELTA, 3),
        'b': row(SIGMA*DELTA**2, D, DELTA, D)}
# One uniform isospin-mean convention for every light slot, also varied below.
ROWS['l'] = (ROWS['u']+ROWS['d'])/2
BASE = DELTA**2 - PI*D - 1/D
PROTON = BASE + SIGMA*TOLL - MARGIN/CHI - ALPHA*(D+1/D)
NEUTRON = BASE + SIGMA/2 + (SIGMA-CHI)*TOLL - MARGIN
NUCLEON = (PROTON+NEUTRON)/2 * ME
STRANGE_STEP = SIGMA/2*AINV*ME
LIGHT_PART = (PROTON+NEUTRON)/6
# Existing borrowed-moment baseline; c/b FC rows used as in the task, explicitly a reading.
LEGACY = {'l': LIGHT_PART, 's': LIGHT_PART + SIGMA/2*AINV,
          'c': ROWS['c'], 'b': ROWS['b']}


def demand(q):
    return ROWS[q]/DELTA


def lines(q):
    return max(1, math.ceil(demand(q)/PI))


def cap(x):
    return min(1., max(0., x))


RULES = {
    # Serial common-phase service: slower / faster; reverse is identically full.
    'ratio': lambda a,b: min(demand(a),demand(b))/max(demand(a),demand(b)),
    'reverse': lambda a,b: cap(max(demand(a),demand(b))/min(demand(a),demand(b))),
    # One orientation budget diluted across the busiest / least busy / both records.
    'fast': lambda a,b: cap(PI/max(demand(a),demand(b))),
    'slow': lambda a,b: cap(PI/min(demand(a),demand(b))),
    'product': lambda a,b: cap(PI/demand(a))*cap(PI/demand(b)),
    'count-ratio': lambda a,b: min(lines(a),lines(b))/max(lines(a),lines(b)),
    'count-fast': lambda a,b: 1/max(lines(a),lines(b)),
    # Opposite reading: phase demand itself occupies a line (no inverse dilution).
    'demand': lambda a,b: cap(max(demand(a),demand(b))/PI),
    # Occupy the unused fraction of the minimal aggregate line capacity.
    'slack': lambda a,b: min(1-demand(a)/(PI*lines(a)), 1-demand(b)/(PI*lines(b))),
}

# Each row is name, reserved lines per flip times aligned-pair change, pair, comparison MeV.
# Direct splittings use cancellation of non-spin terms as a reading, not an experimental identity.
MESONS = [('rho-pi',9,'l','l',775.26-(2*139.570+134.977)/3),
          ('K*-K',9,'l','s',((891.67-493.677)+(895.55-497.611))/2),
          ('phi-eta_s',9,'s','s',1019.461-688.5),
          ('D*-D',9,'l','c',142.0), ('Ds*-Ds',9,'s','c',143.8),
          ('B*-B',9,'l','b',45.4), ('Bs*-Bs',9,'s','b',48.5),
          ('Jpsi-eta_c',9,'c','c',113.0)]
BARYONS = [('Delta-N(BW)',4.5,'l','l',1232-938.92),
           ('Delta-N(pole)',4.5,'l','l',1210-938.92),
           ('Sigma*-Sigma',4.5,'l','s',1384.58-1193.15),
           ('Xi*-Xi',4.5,'l','s',1533.4-1318.28),
           ('Sigma_c*-Sigma_c',4.5,'l','c',2518.41-2453.97),
           ('Sigma_b*-Sigma_b',4.5,'l','b',(5830.32+5834.74-5810.56-5815.64)/2),
           ('Omega_c*-Omega_c',4.5,'s','c',70.7),
           ('Sigma_c-Lambda_c(avg)',3,'l','l',(2*2518.41+2453.97)/3-2286.46),
           ('Sigma_b-Lambda_b(avg)',3,'l','l',(2*(5830.32+5834.74)/2+(5810.56+5815.64)/2)/3-5619.60),
           ('ud bad-good(lattice)',3,'l','l',198.)]


def predictions(rule):
    result = []
    for name,k,a,b,observed in MESONS+BARYONS:
        pred = k*LINE*rule(a,b)
        result.append((name, observed, pred, observed/(k*LINE)))
    result.append(('Sigma-Lambda',1193.15-1115.683,
                   3*LINE*(rule('l','l')-rule('l','s')), None))
    # Conditional signed SpinFlip ledger, not an independently predicted Omega rest.
    omega = NUCLEON + 3*STRANGE_STEP + 9/4*LINE*(rule('l','l')+rule('s','s'))
    result.append(('Omega mass(ledger)',1672.45,omega,None))
    return result


def main():
    data = {name: predictions(rule) for name,rule in RULES.items()}
    data['legacy'] = predictions(lambda a,b: LIGHT_PART**2/(LEGACY[a]*LEGACY[b]))
    if '--json' in sys.argv:
        print(json.dumps({'rows':ROWS, 'line_mev':LINE, 'results':data},indent=2))
        return
    print('# FC rows and proposed demand/line interpretation\n')
    print('|part|row (electron units)|theta=row/43|ceil(theta/pi), min 1|')
    print('|---|---:|---:|---:|')
    for q in ROWS:
        print(f'|{q}|{ROWS[q]:.6f}|{demand(q):.6f}|{lines(q)}|')
    print(f'\nline = {LINE:.6f} MeV; PM light share = {LIGHT_PART:.6f}; strange step = {STRANGE_STEP:.6f} MeV.\n')
    # Several narrow tables keep each candidate visible without a 12-column table.
    keys = list(RULES)+['legacy']
    for start in range(0,len(keys),3):
        group=keys[start:start+3]
        print('|comparison (MeV)|observed|'+'|'.join(group)+'|')
        print('|---|---:|'+'---:|'*len(group))
        for i,(name,obs,_,_) in enumerate(data[group[0]]):
            print(f'|{name}|{obs:.2f}|'+ '|'.join(f'{data[k][i][2]:.2f}' for k in group)+'|')
        print()
    print('## Occupation fractions inferred from direct splits (comparison reading)\n')
    print('|comparison|observed/(reserved lines * line)|')
    print('|---|---:|')
    for name,obs,pred,f in data['ratio']:
        if f is not None: print(f'|{name}|{f:.4f}|')
    print('\n## Light-row sensitivity (same substitution in every light slot)\n')
    print('|light row|ratio K|ratio D|ratio Ds|fast D|count-fast D|')
    print('|---|---:|---:|---:|---:|---:|')
    old=ROWS['l']
    for q in ('u','d'):
        ROWS['l']=ROWS[q]
        vals=[RULES['ratio']('l','s'), RULES['ratio']('l','c'),RULES['ratio']('s','c'),RULES['fast']('l','c'),RULES['count-fast']('l','c')]
        print('|'+q+'|'+'|'.join(f'{x:.5f}' for x in vals)+'|')
    ROWS['l']=old
    print('\nNo objective was minimized, no exponent searched, and no candidate was adjusted after comparison.')


if __name__ == '__main__':
    main()
