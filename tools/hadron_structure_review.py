#!/usr/bin/env python3
"""Cheap structural counterexamples and conservation checks; no fit or spectrum rule.
Run from repo: python3 tools/hadron_structure_review.py [--json]
"""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import importlib.util
import json
import math
import re
import sys

REPO = Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('spin_level_occupancy',REPO/'tools/spin_level_occupancy.py')
pm=importlib.util.module_from_spec(spec)
spec.loader.exec_module(pm)


def imports(path):
    return re.findall(r'^import\s+([\w.]+)',path.read_text(),re.M)


def closure(roots):
    seen=set();todo=list(roots)
    while todo:
        mod=todo.pop()
        if mod in seen: continue
        path=REPO/'src'/Path(*mod.split('.')).with_suffix('.lean')
        if not path.exists(): continue
        seen.add(mod);todo.extend(imports(path))
    return seen


def mm(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(8)) for j in range(8)] for i in range(8)]


def swap(i,j):
    out=[[F(0) for _ in range(8)] for _ in range(8)]
    for n in range(8):
        bits=[(n>>k)&1 for k in range(3)]
        bits[i],bits[j]=bits[j],bits[i]
        m=sum(x<<k for k,x in enumerate(bits));out[m][n]=F(1)
    return out


def triplet(i,j):
    s=swap(i,j)
    return [[(s[a][b]+F(a==b))/2 for b in range(8)] for a in range(8)]


def main():
    allmods={'.'.join(p.relative_to(REPO/'src').with_suffix('').parts)
             for root in ('HadronsSubstrate','HadronConstants') for p in (REPO/'src'/root).glob('*.lean')}
    c=closure(['HadronsSubstrate','HadronConstants'])
    p12,p23,p13=triplet(0,1),triplet(1,2),triplet(0,2)
    a,b=mm(p12,p23),mm(p23,p12)
    comm=[[a[i][j]-b[i][j] for j in range(8)] for i in range(8)]
    assert any(x for row in comm for x in row)
    # Singlet on slots 0/1 tensor a spin-up third slot; norm squared 2, no sqrt needed.
    v=[F(0)]*8;v[1]=1;v[2]=-1
    total=[[p12[i][j]+p23[i][j]+p13[i][j] for j in range(8)] for i in range(8)]
    tv=[sum(total[i][j]*v[j] for j in range(8)) for i in range(8)]
    assert tv==[F(3,2)*x for x in v]
    colours=list(permutations(range(3)))
    marginals=[{tuple(sorted((c[i],c[j]))) for c in colours} for i,j in ((0,1),(0,2),(1,2))]
    assert [len(x) for x in marginals]==[3,3,3]
    phase=lambda q:pm.ROWS[q]/pm.DELTA
    pion=2*pm.AINV-pm.CHI*pm.SIGMA+1/(16-pm.CHI)
    upkeep=pm.AINV-math.pi*pm.DELTA
    old_beta=pion/(2*pm.DELTA);over=2*upkeep/pm.DELTA
    new_beta=(pion-2*upkeep)/(2*pm.DELTA)
    assert math.isclose(2*new_beta+over,pion/pm.DELTA)
    # Positive one-line constituent demands; total cone demand must include them once.
    parts=[phase('u'),phase('u'),phase('d')]
    residual=pm.DELTA-sum(parts)
    slack=3*math.pi-sum(parts)
    assert math.isclose(residual-slack,pm.DELTA-3*math.pi)
    # A capacity bound must follow total intake, not the number of semantic parts.
    budgets=[math.pi,2*math.pi,17*math.pi]
    demands=[phase('u'),phase('s'),phase('c')]
    assert all(d<=c for d,c in zip(demands,budgets))
    assert sum(c-d for c,d in zip(budgets,demands))>3*math.pi
    result={
      'source_coverage':{'reviewed_modules':len(allmods),'unreachable':sorted(allmods-c),
         'transitive_project_libraries':sorted({m.split('.')[0] for m in c}),
         'project_module_count':len(c)},
      'FC_row_lines':{q:{'row':pm.ROWS[q],'lines':pm.ROWS[q]/(math.pi*pm.DELTA),
                         'ceiling':pm.lines(q)} for q in ('u','d','s','c','b')},
      'pion0_conservation':{'mass_events':pion,'old_total_events':(2*old_beta+over)*pm.DELTA,
          'double_count_events':2*upkeep,'new_total_events':(2*new_beta+over)*pm.DELTA,
          'old_beta':old_beta,'new_beta':new_beta,'upkeep_demand':over},
      'nucleon_conservation':{'cone_events':pm.DELTA**2,
          'old_total_events':(pm.DELTA+sum(parts))*pm.DELTA,
          'new_total_events':(residual+sum(parts))*pm.DELTA,
          'capacity_lower_bound':residual-slack},
      'multiline_capacity':{'part_count':3,'intake_in_pi':[1,2,17],
          'slack':sum(c-d for c,d in zip(budgets,demands)), 'false_one_line_bound':3*math.pi},
      'pair_registers':{'each_marginal_states':[len(x) for x in marginals],
          'independent_product':math.prod(len(x) for x in marginals),'joint_candidates':len(colours),
          'triplet_projectors_commute':False,'commutator_max':str(max(abs(x) for row in comm for x in row)),
          'sharp_sum_on_spin_half_state':'3/2'},
      'half_step_is_not_forced':{'full_direction_footprint':pm.SIGMA,
          'half_step_cell_coefficient':pm.SIGMA/2,
          'kaon_hold_plus_step':pm.CHI+pm.SIGMA/2+pm.SIGMA/2,
          'kaon_full_ledger_cells':pm.CHI+pm.SIGMA},
      'probe_share_counterexample':{'total':6,'share_A':[2,2,2],'share_B':[1,2,3],
          'both_sum_to_total':True,'only_A_permutation_symmetric':True},
      'minimum_without_unique_placement':{'placements':[[0],[1]],'minimum_cardinality':1},
      'capacity_sign_gap':{'part_intake':1,'part_demand':0.5,'overhead':0,
                           'own_capacity':-0.25,'budget_inequality_holds':0 <= -0.25+(1-0.5)}}
    if '--json' in sys.argv: print(json.dumps(result,indent=2));return
    for name,data in result.items():
        print(name);print(json.dumps(data,indent=2));print()


if __name__=='__main__': main()
