#!/usr/bin/env python3
"""Exact additive-invariant audit of the native Boolean stream/marker rules.

Densities have rational coefficients and radius r (word length 2r+1). We report
additive functionals modulo spatial differences, retaining the constant. Walsh
characters form a rational basis; canonical masks quotient spatial translations.
Pullback is computed from the native eight-state truth table. The matrix is T-I,
including characters outside the requested radius. A kernel is a complete basis
for all periodic ring sizes, not a test on one small ring.

For radius 0/1, elimination uses Fraction. For nonlinear radius 2, exact modular
rank is combined with rational reconstruction and EXACT rational pullback checks.
The lifted vectors are independently checked modulo the prime; together with
the modular rank, this proves QQ completeness. The C++ implementation uses
the equivalent local-gradient equations in a de Bruijn tree gauge.
The two affine rules use finite character orbits instead of elimination.

Reproduce the Boolean radius-two bases (C++17 compiler, standard library only):
  c++ -O3 -std=c++17 tools/local_invariant_rank.cpp -o /tmp/local_invariant_rank
  python3 tools/additive_invariant_audit.py /tmp/invariants.json --radius 2 \
    --rank-binary /tmp/local_invariant_rank
For the separate mixed-clock on-site certificate, add --clock-onsite.
Add --mirror-sectors to test marker perturbations of the static unit mirror.
The coefficient JSON uses one dictionary per density, keyed by Walsh mask.
A mask selects F/B/marker bits in consecutive three-bit blocks. Its character
is (-1) raised to their bit sum. Each dictionary lists rational coefficients.
The canonical translation gauge removes leading empty blocks. Any Q-linear
combination of the listed vectors is conserved; every such additive functional
of the requested radius is represented, modulo spatial differences.

This is a historical deterministic comparison, not particle generator selection.
The former native-table Lean certificate is archived in git 9df4480.
This program checks its scatter implementation against the same table.
The full 344-state mixed clock/packet radius-two problem and generic labelled
collision alphabets are NOT classified by this program. --clock-onsite checks
only on-site clock/packet densities using an exact necessary-rank certificate;
constant and packet number are globally conserved in this comparison model.
The former joint-clock Lean certificates are archived in git 9df4480.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm
from random import Random
from time import monotonic
import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from functools import lru_cache

P = 2147483647
assert all(P % d for d in range(2, isqrt(P)+1))
INVERSES = {2**k: pow(2**k, P-2, P) for k in range(32)}
NATIVE_TABLE = [[[0, 1, 2, 3, 4, 6, 5, 7], [0, 1, 2, 7, 4, 6, 5, 3]], [[0, 5, 6, 3, 4, 1, 2, 7], [0, 5, 6, 7, 4, 1, 2, 3]], [[0, 5, 6, 3, 4, 2, 1, 7], [0, 5, 6, 7, 4, 2, 1, 3]], [[0, 6, 5, 3, 4, 1, 2, 7], [0, 6, 5, 7, 4, 1, 2, 3]], [[0, 6, 5, 3, 4, 2, 1, 7], [0, 6, 5, 7, 4, 2, 1, 3]]]

def scatter(z, kind, double_flip):
    forward, backward, marker = z & 1, (z >> 1) & 1, z >> 2
    if forward == backward:
        return forward + 2*backward + 4*(marker ^ (double_flip if forward else 0))
    turn = marker if kind in (0,2) else 0 if kind == 1 else 1-marker if kind == 3 else 1
    if turn:
        forward, backward = backward, forward
    return forward + 2*backward + 4*(marker ^ (kind != 0))

for _k, _b, _s in product(range(5), range(2), range(8)):
    assert scatter(_s, _k, _b) == NATIVE_TABLE[_k][_b][_s]

def normalize(a):
 while a and not a&7:a>>=3
 return a

def image(a,kind):
 out=0
 for i in range((a.bit_length()+2)//3):
  cell=(a>>(3*i))&7
  if cell&1:out^=1<<(3*i+(kind==4))
  if cell&2:out^=1<<(3*(i+2)+(kind!=4))
  if cell&4:out^=7<<(3*(i+1))
 return normalize(out)

def table(k,b):
 result=[]
 for output in range(8):
  result.append({input:Q(sum((-1)**(((output&scatter(s,k,b)).bit_count()+(input&s).bit_count())%2) for s in range(8)),8) for input in range(8)})
 return [{a:b for a,b in p.items() if b} for p in result]

def expansion(mask,local):
 n=(mask.bit_length()+2)//3
 wanted={}
 for i in range(n):
  cell=(mask>>(3*i))&7
  if cell&1:wanted[i]=wanted.get(i,0)^1
  if cell&2:wanted[i+2]=wanted.get(i+2,0)^2
  if cell&4:wanted[i+1]=wanted.get(i+1,0)^4
 polynomial={0:Q(1)}
 for i,bits in wanted.items():
  if bits:
   polynomial={m^(v<<(3*i)):a*b for m,a in polynomial.items() for v,b in local[bits].items()}
 out={}
 for m,a in polynomial.items():
  key=normalize(m);out[key]=out.get(key,0)+a
 return {i:a for i,a in out.items() if a}

class Gauss:
 def __init__(self):self.rows={}
 def add(self,v):
  v=dict(v)
  while v:
   p=max(v)
   if p not in self.rows:
    c=v[p];self.rows[p]={i:a/c for i,a in v.items()};return
   c=v[p]
   for i,a in self.rows[p].items():
    z=v.get(i,0)-c*a
    if z:v[i]=z
    else:v.pop(i,None)
 def kernel(self,n):
  result=[]
  for j in range(n):
   if j in self.rows:continue
   v={j:Q(1)}
   for p,row in sorted(self.rows.items()):
    a=-sum(a*v.get(i,0) for i,a in row.items() if i!=p)
    if a:v[p]=a
   result.append(v)
  return result


class Modular:
 def __init__(self):self.rows={}
 def add(self,row):
  v=dict(row)
  while v:
   pivot=max(v)
   if pivot not in self.rows:
    inv=pow(v[pivot],P-2,P)
    self.rows[pivot]={i:a*inv%P for i,a in v.items()};return
   c=v[pivot]
   for i,a in self.rows[pivot].items():
    z=(v.get(i,0)-c*a)%P
    if z:v[i]=z
    else:v.pop(i,None)
 def basis(self,n):
  for j in range(n):
   if j in self.rows:continue
   v={j:1}
   for p,row in sorted(self.rows.items()):
    a=-sum(a*v.get(i,0) for i,a in row.items() if i!=p)%P
    if a:v[p]=a
   yield v

def reconstruct(c):
 a,b=P,c;x,y=0,1;bound=isqrt(P//2)
 while abs(b)>bound:
  k=a//b;a,b=b,a-k*b;x,y=y,x-k*y
 if y<0:b,y=-b,-y
 if y==0 or y>bound or gcd(b,y)!=1 or (b-c*y)%P:raise ArithmeticError('reconstruct')
 return Q(b,y)


def nodes_at_radius(radius):
    return [0] + [m for m in range(1, 1 << (3*(2*radius+1))) if m & 7]


def affine_basis(kind, nodes):
    domain = set(nodes)
    images = {m: image(m, kind) for m in nodes}
    assert len(set(images.values())) == len(nodes)
    visited, basis = set(), []
    for initial in nodes:
        if initial in visited:
            continue
        path, positions, state = [], {}, initial
        while state in domain and state not in visited and state not in positions:
            positions[state] = len(path)
            path.append(state)
            state = images[state]
        if state in positions:
            assert positions[state] == 0
            basis.append({m: Q(1) for m in path})
        visited.update(path)
    return basis


def integer_local_table(local):
    result = []
    for polynomial in local:
        denominator = lcm(*(v.denominator for v in polynomial.values()))
        result.append((denominator, {m: int(v*denominator) for m,v in polynomial.items()}))
    return result


def integer_column(mask, local):
    length = (mask.bit_length()+2)//3
    desired = {}
    for i in range(length):
        cell = (mask >> (3*i)) & 7
        if cell & 1: desired[i] = desired.get(i,0) ^ 1
        if cell & 2: desired[i+2] = desired.get(i+2,0) ^ 2
        if cell & 4: desired[i+1] = desired.get(i+1,0) ^ 4
    polynomial, denominator = {0:1}, 1
    for i, bits in desired.items():
        if bits:
            scale, terms = local[bits]
            denominator *= scale
            polynomial = {m ^ (v << (3*i)): a*b for m,a in polynomial.items() for v,b in terms.items()}
    out = {}
    for m,a in polynomial.items():
        key = normalize(m)
        out[key] = out.get(key,0)+a
    out[mask] = out.get(mask,0)-denominator
    return {m:a for m,a in out.items() if a}, denominator


def verify(basis, local):
    # Clearing exact denominators makes the QQ residual an integer check.
    integer_table = integer_local_table(local)
    cached = lru_cache(maxsize=128)(lambda m: integer_column(m, integer_table))
    for vector in basis:
        residual = {}
        denominator = lcm(*(a.denominator for a in vector.values()))
        max_length = max(((m.bit_length()+2)//3 for m in vector), default=0)
        image_scale = lcm(*(d for d,_ in integer_table)) ** (max_length+2)
        for mask, coefficient in vector.items():
            polynomial, column_scale = cached(mask)
            assert image_scale % column_scale == 0
            factor = int(coefficient*denominator) * (image_scale//column_scale)
            for out, value in polynomial.items():
                new = residual.get(out,0)+factor*value
                if new: residual[out] = new
                else: residual.pop(out,None)
        assert not residual, 'Exact QQ pullback check failed'


def packed_basis(binary, kind, flip, radius, nodes):
    with tempfile.TemporaryDirectory(prefix='physicslib-invariant-') as directory:
        output = Path(directory)/'rank.json'
        subprocess.run([str(binary.resolve()),str(kind),str(flip),str(radius),str(output)], check=True)
        data = json.loads(output.read_text())
    assert data['prime'] == P and data['variables'] == len(nodes)
    basis = []
    independent = Modular()
    for raw in data['basis_mod']:
        # A modular kernel vector has arbitrary scale. Choose a small signed
        # pivot before rational reconstruction, then check over Q below.
        pivot = min(raw.values(), key=lambda v: min(v, P-v))
        scale = pow(pivot, P-2, P)
        vector = {int(m):reconstruct(v*scale % P) for m,v in raw.items()}
        basis.append(vector)
        independent.add({m:a.numerator*pow(a.denominator,P-2,P)%P
                         for m,a in vector.items()})
    assert len(basis)+data['rank'] == len(nodes)
    assert len(independent.rows) == len(basis)
    return basis


def classify(kind, double_flip, radius, rank_binary=None):
    start = monotonic()
    nodes = nodes_at_radius(radius)
    local = table(kind, double_flip)
    method = 'rational character-orbit basis'
    if double_flip == 0 and kind in (1,4):
        basis = affine_basis(kind, nodes)
    elif radius == 2 and rank_binary:
        method = 'sparse exact modular rank plus verified rational basis'
        basis = packed_basis(rank_binary,kind,double_flip,radius,nodes)
    else:
        equations = {}
        modular = radius == 2
        for column, mask in enumerate(nodes):
            polynomial = expansion(mask, local)
            polynomial[mask] = polynomial.get(mask, 0)-1
            for out, value in polynomial.items():
                if value:
                    coefficient = value.numerator*INVERSES[value.denominator] % P if modular else value
                    equations.setdefault(out, {})[column] = coefficient
        if modular:
            method = 'exact modular rank plus verified rational basis'
            short = [r for r in equations.values() if len(r) <= 3]
            long = [r for r in equations.values() if len(r) > 3]
            Random(43).shuffle(long)
            elimination = Modular()
            for row in short+long:
                elimination.add(row)
                # The two globally conserved rational vectors supply an upper bound.
                if kind in (2,3) and len(elimination.rows) == len(nodes)-2:
                    break
            basis = [{nodes[j]: reconstruct(value) for j, value in v.items()}
                     for v in elimination.basis(len(nodes))]
        else:
            method = 'exact rational row elimination'
            elimination = Gauss()
            for row in sorted(equations.values(), key=len):
                elimination.add(row)
            basis = [{nodes[j]: value for j, value in v.items()}
                     for v in elimination.kernel(len(nodes))]
        assert len(basis)+len(elimination.rows) == len(nodes)
    verify(basis, local)
    print(kind, double_flip, radius, len(basis), method, f'{monotonic()-start:.1f}s', flush=True)
    return dict(kind=kind, double_flip=double_flip, radius=radius,
                quotient_variables=len(nodes), dimension=len(basis), method=method,
                modulus=P if radius == 2 and 'modular' in method else None,
                basis=[{str(mask): str(value) for mask,value in v.items()} for v in basis])


def clock_onsite():
    # Every row is a necessary conservation equation from a concrete ring state.
    # Exact rank 342 plus the two globally conserved vectors proves completeness.
    elimination = Gauss()
    rng = Random(43)
    witnesses = []
    for trial in range(10000):
        length = 3+trial % 3
        before = [rng.randrange(344) for _ in range(length)]
        scattered = [scatter(v % 8, 4 if v // 8 == 0 else 1, 0) for v in before]
        after = [8*((before[x]//8+1) % 43) + (scattered[(x-1) % length] & 1)
                 + (scattered[(x+1) % length] & 2) + (scattered[x] & 4)
                 for x in range(length)]
        equation = {}
        for value in after: equation[value] = equation.get(value, Q(0))+1
        for value in before: equation[value] = equation.get(value, Q(0))-1
        equation = {i:a for i,a in equation.items() if a}
        previous_rank = len(elimination.rows)
        elimination.add(equation)
        if len(elimination.rows) > previous_rank:
            witnesses.append(before)
        if len(elimination.rows) == 342:
            break
    assert len(elimination.rows) == 342
    # Exact checks of the two proposed rational basis vectors on each witness row.
    for row in elimination.rows.values():
        assert sum(row.values()) == 0
        assert sum(a*((i & 1)+((i >> 1) & 1)) for i,a in row.items()) == 0
    return dict(alphabet=344, radius=0, dimension=2, rank=342,
                basis=['constant site density', 'forward occupancy + backward occupancy'],
                necessary_rank_witnesses=witnesses,
                sufficiency='historical packet-number and site-count argument; Lean certificate archived at 9df4480')


def static_marker_sectors(results):
    """Exact n=43 single-marker tests of mirror43 at all 86 orbit phases.

    Kind 0/no flip is already separated by marker count (radius one suffices).
    For the double-flip variant use the COMPLETE radius-two basis. This tests
    preservation of those mathematical accounts, not a selected physical energy.
    """
    answer = []
    for flip in [0,1]:
        radius = 1 if flip == 0 else 2
        row = next(r for r in results if r['kind'] == 0 and
                   r['double_flip'] == flip and r['radius'] == radius)
        length = 2*radius+1
        size = 1 << (3*length)
        tables = []
        for raw in row['basis']:
            vector = {int(m):Q(c) for m,c in raw.items()}
            denominator = lcm(*(c.denominator for c in vector.values()))
            values = [0]*size
            for m,c in vector.items(): values[m] = int(c*denominator)
            step = 1
            while step < size:
                for start in range(0,size,2*step):
                    for i in range(start,start+step):
                        x,y = values[i],values[i+step]
                        values[i],values[i+step] = x+y,x-y
                step *= 2
            tables.append(values)
        x,d = 0,0
        excluded = admitted = 0
        outcomes,examples = {},[]
        for phase in range(86):
            state = [4 if j == 0 else 0 for j in range(43)]
            state[x] |= 1 << d
            for error in range(43):
                changed = []
                for j in range(length):
                    i = (error-j) % 43
                    word = sum(state[(i+k)%43] << (3*k) for k in range(length))
                    changed.append((word,word ^ (4 << (3*j))))
                same = all(sum(table[z]-table[w] for w,z in changed) == 0
                           for table in tables)
                if not same:
                    excluded += 1
                    continue
                admitted += 1
                markers = {0} ^ {error}
                xx,dd,t,turns,drift = x,d,0,0,0
                while True:
                    local = (1 << dd) + (4 if xx in markers else 0)
                    output = scatter(local,0,flip)
                    next_direction = (output >> 1) & 1
                    assert (output >> 2) == (local >> 2)
                    turns += next_direction != dd
                    dd = next_direction
                    xx = (xx+1-2*dd) % 43
                    t += 1
                    drift += 1-2*dd
                    if (xx,dd) == (x,d): break
                    assert t <= 86
                outcome = (t,turns,str(Q(43*turns,t)),drift)
                outcomes[str(outcome)] = outcomes.get(str(outcome),0)+1
                if len(examples) < 3:
                    examples.append(dict(phase=phase,error_site=error,outcome=outcome))
            output = scatter(state[x],0,flip)
            d = (output >> 1) & 1
            x = (x+1-2*d) % 43
        assert (x,d) == (0,0)
        answer.append(dict(kind=0,double_flip=flip,radius=radius,
                           tests=86*43,excluded=excluded,admitted=admitted,
                           outcomes=outcomes,examples=examples))
    return answer


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output')
    parser.add_argument('--radius', type=int, choices=[0,1,2], default=1)
    parser.add_argument('--kind', type=int, choices=range(5))
    parser.add_argument('--double-flip', type=int, choices=[0,1])
    parser.add_argument('--include-affine-radius-two', action='store_true')
    parser.add_argument('--clock-onsite', action='store_true')
    parser.add_argument('--rank-binary', type=Path, help='Compiled tools/local_invariant_rank.cpp (recommended for radius 2)')
    parser.add_argument('--mirror-sectors', action='store_true', help='Require radius 2 and both kind-0 variants; test invariant-preserving marker perturbations')
    args = parser.parse_args()
    if args.mirror_sectors and (args.radius != 2 or args.kind not in (None,0) or args.double_flip is not None):
        parser.error('--mirror-sectors requires --radius 2 and both kind-0 variants')
    kinds = [args.kind] if args.kind is not None else range(5)
    flips = [args.double_flip] if args.double_flip is not None else range(2)
    results = [classify(k,b,r,args.rank_binary) for r in range(args.radius+1) for k,b in product(kinds,flips)]
    if args.include_affine_radius_two and args.radius < 2:
        results += [classify(k,0,2,args.rank_binary) for k in [1,4]]
    data = dict(scope='homogeneous additive Boolean functionals; all ring sizes; modulo spatial differences; constant retained',
                character_encoding='Three bits per site: F, B, marker. Mask m denotes (-1)^(selected-bit sum). Density is sum of listed characters.',
                native_table='historical table certificate archived in git 9df4480', results=results)
    if args.mirror_sectors:
        data['static_marker_sectors'] = static_marker_sectors(results)
    if args.clock_onsite:
        data['stored_clock_onsite'] = clock_onsite()
    with open(args.output, 'w') as out:
        json.dump(data, out)
