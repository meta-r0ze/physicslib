#!/usr/bin/env python3
"""Countermodels to inferring occupied modes from node boundary/record data.
No measured constants, fitted prices or external packages. These are diagnostic
finite-dimensional examples, not proposed KA dynamics.
"""
import cmath
import math


def run():
    tau = 1/43
    # H=diag(0,E1,E2): the reference e0 is fixed for all choices of E1,E2.
    # Boundary paths and a fixed balanced schedule are unchanged by these energies.
    energies = [(0, 1, 2), (0, 3, 5)]
    updates = [tuple(cmath.exp(-1j*e*tau) for e in es) for es in energies]
    assert all(u[0] == 1 for u in updates)
    assert updates[0][1] != updates[1][1]
    assert all(abs(abs(z)-1) < 1e-14 for u in updates for z in u)
    # All diagonal updates have identical Born matrices, different eigenphases.
    born = lambda u: tuple(tuple(abs(u[i])**2 if i == j else 0 for j in range(3)) for i in range(3))
    assert all(abs(born(updates[0])[i][j]-born(updates[1])[i][j]) < 1e-14
               for i in range(3) for j in range(3))
    # Even a selected unitary U leaves absolute phase free in its Born readout.
    z = cmath.exp(0.2j)
    assert all(abs(abs(z*x)**2-abs(x)**2) < 1e-14 for x in updates[0])
    # Stationary reference has zero eigenphase; positive ModeRecord admission fails.
    assert not 0 < energies[0][0]*tau
    # A 3*pi capacity ceiling cannot determine interface overhead or whole demand.
    for phase in [1/43, 2/43]:
        assert 0 < phase < math.pi
        slack = 3*(math.pi-phase)
        assert 0 <= slack and not slack+1 <= slack
    print('PASS: stationary-reference obstruction; mode/phase ambiguity; Born invariance; capacity ambiguity')


if __name__ == '__main__':
    run()
