#!/usr/bin/env python3
"""Test existing node-hop candidates; select no operator, phase, mode or duration.

Literal matrices come from ConcreteFermion, not a new representation. Algebra
certificates are in ParticleTransfer.NodeHopPhase. Numerical spectra here are cheap
checks, not Lean certificates or physical assignments. The reference carrier's
axis zero and the spacetime clock axis are different spaces. The extra-direction
wall hop is not a temporal shift. This script does not change any reported value.
"""
from pathlib import Path
import ast
import math
import numpy as np
from cycle_carrier_phase import ROOT, declaration, literal, matrix_literal, matmul


def spin_matrix(name):
    raw = literal('src/E8Action/ConcreteFermion.lean', name)
    return np.array([[ast.literal_eval(x.strip().replace('Complex.I','1j'))
                      for x in row.split(',')] for row in raw[1:-1].split(';')], dtype=complex)


beta, gamma = spin_matrix('beta'), spin_matrix('gamma')
one = np.eye(4)
projector = (one+gamma)/2
hop = -beta@projector
assert np.array_equal(hop@hop, np.zeros((4,4)))
assert np.array_equal(projector@hop@projector, np.zeros((4,4)))
assert np.array_equal(projector@beta@projector, np.zeros((4,4)))
wall = np.block([[np.zeros((4,4)),hop],[hop.conj().T,np.zeros((4,4))]])
assert np.allclose(np.linalg.eigvalsh(wall),[-1,-1,0,0,0,0,1,1])
chart = matrix_literal('src/ParticleSubstrate/ClockSymmetry.lean','chartMatrix')
basis = matrix_literal('src/E8Substrate/Channels.lean','sectorBasis',transpose=True)
assert all(x==0 for row in matmul(chart,basis)[:4] for x in row[4:])

print('Operator audit (none identified as the generation-changing node operator):')
print('| object | restricted to one chirality | spectrum / phase |')
print('| clock-axis Clifford beta | zero | full beta eigenvalues +1,-1 are not step phases |')
print('| directed extra-wall hop -beta P+ | zero | nilpotent, eigenvalues all 0; not unitary |')
print('| Hermitian two-slice wall generator | not a scalar chiral step | -1,-1,0,0,0,0,1,1 |')
print('| axisStep(beta, cos tau, i sin tau) | cos(tau) P+ | full phases +/-tau; tau supplied |')
for tau in (0,math.pi/2):  # Distinct free-duration witnesses, not a phase search.
    update = math.cos(tau)*one+1j*math.sin(tau)*beta
    assert np.allclose(update.conj().T@update,one)
    assert np.allclose(projector@update@projector,math.cos(tau)*projector)
print('Exact placement check: internal embedding has zero spacetime chart components.')
print('No node-event operator, transport eigenvector or duration is selected.')
for name in ('beta','gamma'):
    print('source:', declaration('src/E8Action/ConcreteFermion.lean',name)[1])
print('source:', declaration('src/E8Action/ConfinedCarrier.lean','axisStep')[1])

# Read the exact constant expression from Lean; no second baseline is stored.
import operator
import cmath

def real_expression(expression):
    expression=' '.join(expression.split()).replace('Real.pi',repr(math.pi)).replace('^','**')
    tree=ast.parse(expression,mode='eval')
    operations={ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul,
                ast.Div:operator.truediv,ast.Pow:operator.pow}
    def visit(x):
        if isinstance(x,ast.Constant) and isinstance(x.value,(int,float)): return x.value
        if isinstance(x,ast.BinOp) and type(x.op) in operations:
            return operations[type(x.op)](visit(x.left),visit(x.right))
        if isinstance(x,ast.List): return [visit(v) for v in x.elts]
        raise ValueError(ast.dump(x))
    return visit(tree.body)

exact,_=declaration('src/E8Substrate/Impedance.lean','geometricIndex_exact')
z=real_expression(exact.split('geometricIndex =',1)[1].split(':=',1)[0])
s12=math.pi/14
vub=1/(2*z+math.pi)
vcb=(math.pi+2)/(z-4*math.pi)
triangle=math.degrees(math.acos(vub/(s12*vcb)))
pmns_inputs=literal('src/ParticleTransfer/PMNS.lean','sineSquared').replace('E8Substrate.geometricIndex',repr(z))
# Evaluate the canonical balance law directly, including its column choice.
rule,_=declaration('src/ParticleTransfer/PMNS.lean','cosDelta')
rule=rule.split(':=',1)[1].split('/-',1)[0]
for i,x in enumerate(real_expression(pmns_inputs)):
    for name,v in [('sineSquared',x),('cosine',math.sqrt(1-x)),('sine',math.sqrt(x))]:
        rule=rule.replace(f'{name} {i}',repr(v))
cos_pmns=real_expression(rule)
pmns_delta=360-math.degrees(math.acos(cos_pmns))
print('\nFlux algebra:')
print('common vector phase cancels; mixed flux / positive modulus = conj(u1*u2)^2')
print('equal node phases: conj(u)^4. All-six-wall-side ansatz: conj(u)^6 (different input).')
for th1,th2 in [(0,0),(math.pi/2,math.pi/2),(math.pi/2,0)]:
    # Discrete operator witnesses only, not an angle scan or fit.
    u1,u2=cmath.exp(1j*th1),cmath.exp(1j*th2)
    reduced=lambda t1,t2: t1*t2.conjugate()/2
    flux=reduced(-1j,-1j)*reduced(u1.conjugate(),u1)*reduced(u2.conjugate(),u2)
    assert abs(flux-(u1*u2).conjugate()**2/8)<1e-14
print('| sector | motion-derived Phi | pull | comparison only |')
print(f'| quark | undefined | undefined | removal corner (CKM.delta) {triangle:.6f}; gamma 65.9 +/- 3.4 deg |')
print(f'| lepton | undefined | not applicable | PMNS sum-rule delta {pmns_delta:.6f} deg; cos delta {cos_pmns:.9f} |')
for phi in (0,180):
    print(f'Conditional real flux: Phi={phi} deg, gamma pull={(phi-65.9)/3.4:+.3f}; not a node prediction.')
print('No parameter-free node phase or comparison theorem is justified; CKM and PMNS unchanged.')

# Exact permutation-orbit tests. These are NOT continuous phase evolutions.
from collections import Counter
from itertools import product
from cycle_carrier_phase import glue, norm, matvec
import re

def cycle_lengths(states,advance):
    unseen=set(states)
    lengths=[]
    while unseen:
        start=min(unseen)
        current=start
        seen=set()
        while current not in seen:
            seen.add(current)
            current=advance(current)
        assert current==start and seen<=unseen
        unseen-=seen
        lengths.append(len(seen))
    return sorted(lengths)

raw=literal('src/E8Action/Machine/CarrierWeyl.lean','realMatrix')
matrices=[[[int(x) for x in re.findall(r'-?\d+',row)] for row in block.split(';')]
          for block in re.findall(r'!!\[([^\]]+)\]',raw)]
print('\nPeriod-21 audit (minimal orbit lengths, not state counts):')
for c in (1,2):
    carriers=[v for v in product(range(-2,3),repeat=4) if norm(v)==4 and glue(v)==c+1]
    for g,matrix in enumerate(matrices):
        lookup=list(map(list,zip(*matrix)))  # CarrierWeyl.lookup_coordinates.
        lengths=cycle_lengths(carriers,lambda v: matvec(lookup,v))
        assert set(lengths)<={1,2,4}
        print('spinor class',c,'native generator',g,dict(Counter(lengths)))
ports=list(product(range(43),(False,True)))
def step(markers,p):
    x,d=p
    d=d^(x in markers)
    return ((x+(-1 if d else 1))%43,d)
assert cycle_lengths(ports,lambda p: step({0},p))==[86]
assert cycle_lengths(ports,lambda p: step(set(),p))==[43,43]
for width in range(1,43):
    lengths=cycle_lengths(ports,lambda p: step({0,width},p))
    assert lengths==sorted([2*width,2*(43-width)]) and 21 not in lengths
print('WallRestPhase: unmarked 43+43, one marker 86; every two-marker width 1..42 has even orbit lengths.')
print('CarrierDirectionRegister: 5 labels; packet: 16 labels; 21 is their sum, with no supplied joint successor.')
print('StrangeCarrier.lineFootprint counts 5 addresses, residual_eq counts 167; neither defines a spinor time step.')
print('OddCarrierPhase.phase_sector has exp(-i gap(p)*t), with p,t supplied. Its quarter-time programs choose an angle, not a period 21.')
coincidence=4*360/21
print(f'Comparison ONLY: four steps on an ASSUMED 21-cycle would give {coincidence:.6f} deg, pull {(coincidence-65.9)/3.4:+.3f}. No such node-motion cycle was found.')


print('\nRanked hypotheses: cheap tests (no fits):')
alpha_blocks=re.findall(r'!!\[([^\]]+)\]', literal('src/E8Action/ConcreteFermion.lean','alpha'))
alpha=[np.array([[ast.literal_eval(x.strip().replace('Complex.I','1j')) for x in row.split(',')]
                 for row in block.split(';')],dtype=complex) for block in alpha_blocks]
normal0=np.array([1,-1,0])/math.sqrt(2)
normal2=np.array([1,1,0])/math.sqrt(2)
reflection=lambda normal: beta@gamma@sum(normal[j]*alpha[j] for j in range(3))
u0,u2=reflection(normal0),reflection(normal2)
spin_word=u0@u2@u0@u2
assert np.allclose(spin_word,-one) and np.allclose(spin_word@spin_word,one)
print('1 Protocol/Map Berry path: specified [0,2,0,2] lift is -I; twice gives I. No node path/eigenline/connection is selected.')
c12=math.sqrt(1-s12*s12)
c13=math.sqrt(1-vub*vub)
s23=vcb/c13
c23=math.sqrt(1-s23*s23)
A,B=s12*s23,c12*c23*vub
for angle in (0,math.pi/2,math.pi):
    q=abs(A-B*cmath.exp(1j*angle))**2
    recovered=(A*A+B*B-q)/(2*A*B)
    assert abs(recovered-math.cos(angle))<1e-12
print('2 Toll/Rule3 fourth modulus: exact CKM inverse-cosine identity passes. Repo Vtd/Vts read supplied delta; no independent B-mixing path was found.')
for phase in (0,math.pi/2,math.pi):
    amplitude=cmath.exp(1j*phase-0.5)  # Same arbitrary test cost, not a physical price.
    assert abs(abs(amplitude)**2-math.exp(-1))<1e-14
flags=[(1-math.cos(x))/2 for x in (0,math.pi/2,math.pi)]
assert np.allclose(flags,[0,0.5,1])
print('3 Reversible-Encoding phase: fixed-cost rates are phase-blind; reference-comparison flags at 0,pi/2,pi are 0,1/2,1. Nonzero holonomy needs a physical boundary constraint.')
for source,load in ((1,1),(1,2),(2,1)):
    r=(load-source)/(load+source)
    assert isinstance(r,float) and -1<r<1
print('4 Rule3 reflection: existing positive-real law gives real r (sign phases only). Complex reactive/frequency response is missing.')
print('5 Clock/program selection: periods and phase-circuit inventory above leave mode, rate, duration and node-event assignment free.')
# A non-real hexagon flux with equal class weights still admits common circulant frames.
# Verify directly instead of assigning its argument to the CKM phase.
def triangle_matrix(u):
    h=np.zeros((3,3),dtype=complex)
    for i,j in ((0,1),(1,2),(2,0)):
        h[i,j]=-u.conjugate()**2/2
        h[j,i]=h[i,j].conjugate()
    return h
h1,h2=triangle_matrix(cmath.exp(1j*math.pi/7)),triangle_matrix(cmath.exp(1j*math.pi/5))
assert np.allclose(h1@h2,h2@h1)
print('Uniform-weight sector matrices commute even with non-real flux; flux is not by itself an observable mixing-phase derivation.')
