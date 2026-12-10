#!/usr/bin/env python3
"""Test existing node-hop candidates; select no operator, phase, mode or duration.

Literal matrices come from ConcreteFermion, not a new representation. Algebra
certificates are in PMFlavor.NodeHopPhase. Numerical spectra here are cheap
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
    raw = literal('src/PMAction/ConcreteFermion.lean', name)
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
chart = matrix_literal('src/PMKAutomaton/ClockSymmetry.lean','chartMatrix')
basis = matrix_literal('src/PMSubstrate/Channels.lean','sectorBasis',transpose=True)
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
    print('source:', declaration('src/PMAction/ConcreteFermion.lean',name)[1])
print('source:', declaration('src/PMAction/ConfinedCarrier.lean','axisStep')[1])
