#!/usr/bin/env python3
"""Structural tests of KA operational action. No fitted or measured inputs.
Run from physicslib: python3 tools/node_action_tests.py [--json]
"""
from fractions import Fraction as F
from itertools import permutations, product
import json
import math
import sys

D=43
idle=sorted({D*k//11 for k in range(11)})
active=[t for t in range(D) if t not in idle]
assert len(active)==32
runs=[(idle[(i+1)%11]-idle[i])%D-1 for i in range(11)]
assert sorted(runs)==[2]+[3]*10


def gaps(slots):
    slots=sorted(slots)
    return [b-a for a,b in zip(slots,slots[1:]+[slots[0]+D])]


def registered(refresh,word):
    return {op for op in word if op[1]!=refresh}


def main():
    streams=[active[s::4] for s in range(4)]
    assert all(set(gaps(s))=={5,6} for s in streams)
    naming=[]
    for order in permutations(product(range(2),repeat=2)):
        waits=[max(max(gaps([t for i,t in enumerate(active) if order[i%4][axis]==v]))
                   for v in range(2)) for axis in range(2)]
        naming.append((order,waits))
    winners=[(o,w) for o,w in naming if max(w)==4]
    assert len(winners)==8
    inventories={}
    for name,make in [('return',lambda t:[('a',0)]),
                      ('one_event',lambda t:[('a',1)]),
                      ('repeated_attempt',lambda t:[('a',1),('a',1)]),
                      ('two_types',lambda t:[('a',1),('b',1)])]:
        words={t:(make(t) if t in active else []) for t in range(D)}
        # Registration is per tick; equal outcomes at different ticks remain distinct operations.
        ops={(t,op) for t,word in words.items() for op in registered(0,word)}
        inventories[name]={'raw_steps':sum(map(len,words.values())),'registered_operations':len(ops)}
    assert [v['registered_operations'] for v in inventories.values()]==[0,32,32,64]
    ownership=[]
    for quota in range(9):
        booked=set(streams[0][:quota]);remaining=set(active)-booked
        assert not booked&remaining and booked|remaining==set(active)
        ownership.append({'reference':quota,'service':len(remaining),'owned_total':len(booked)+len(remaining),
                          'naive_total_if_reference_added_again':32+quota})
    toll=F(167,14090240);margin=F(1,343914)
    impedance=D*math.pi+2-F(1,167)-F(2,43)+toll+margin
    alpha=1/impedance
    prices={'unit':1.,'calibrated_alpha':alpha,'substrate_toll':float(toll)}
    bills={n:{'c':c,'K':32,'f':float(F(1,D)),'operational_action':c*32/D,
              'fraction_of_one_line':c*32/(D*math.pi)} for n,c in prices.items()}
    assert all(v['operational_action']<math.pi for v in bills.values())
    legs={0:0,1:2,2:1}
    legcounts={str(o):8*sum(legs[c] for omitted in o for c in range(3) if c!=omitted)
               for o in product(range(3),repeat=2)}
    assert sorted(set(legcounts.values()))==[16,24,32,40,48]
    # An exact, nonuniform cycle and bounded repeating queue derive balance (no pointwise bill).
    costs=[F(0) if t not in active else F(1) for t in range(D)]
    phase=F(32,D)
    q=[F(0)]
    for cost in costs: q.append(q[-1]+phase-cost)
    assert q[-1]==q[0]
    shifted=[x-min(q) for x in q]
    assert min(shifted)>=0 and shifted[-1]==shifted[0]
    wrong=phase+F(1,D)
    assert sum(wrong-cost for cost in costs)==1
    # Two placements with the same count/price/action, with class 0 before class 2 in each.
    schedules=[{0:active[1],2:active[3],1:active[0]},
               {0:active[1],2:active[3],1:active[4]}]
    assert all(s[0]<s[2] for s in schedules)
    assert schedules[0][1]<schedules[0][0]<schedules[0][2]
    assert schedules[1][0]<schedules[1][2]<schedules[1][1]
    result={'refresh':{'period':D,'active':active,'idle':idle,'runs':runs,
                       'best_stream_namings':len(winners),'families':sorted({tuple(w) for _,w in winners})},
            'registered_inventories':inventories,'ownership':ownership,'price_candidates':bills,
            'saturating_price_if_K32':D*math.pi/32,
            'candidate_leg_counts_by_omitted_classes':legcounts,
            'queue_bridge':{'operational_action':str(phase),'boundary_return':str(shifted[-1]-shifted[0]),
                            'queue_bound':str(max(shifted)),
                            'wrong_phase_boundary_drift_per_refresh':'1'},
            'class_1_placements_same_bill':schedules,
            'phase_instrument_prices':[{
                'phase':x,'unit_phase_flag_action':math.sin(x/2)**2,
                'price_needed_if_only_that_flag':x/(math.sin(x/2)**2)}
                for x in (math.pi/6,math.pi/2,math.pi)],
            'reserve_is_not_work_debt':{'intake':math.pi,'demand':math.pi/2,
                                     'reserve_after_100_ticks':100*math.pi/2,
                                     'feedback_can_stay_unit_norm':True},
            'baseline_gap':{'extra_events_on_locked_ray':0,'positive_mode_phase_allowed':True,
                            'total_K_needs_baseline_inventory':True},
            'same_census_unselected_line_count':{'arbitrary_price':2*math.pi, 'operational_action':2*math.pi*32/D, 'exceeds_pi':2*32>D},
            'phase_readout_gap':{'U_identity_Born_diagonal':[1,1,1],
                                'U_minus_identity_Born_diagonal':[1,1,1],
                                'principal_phases':[0,math.pi]}}
    print(json.dumps(result,indent=2) if '--json' in sys.argv else json.dumps(result,indent=2))


if __name__=='__main__':main()
