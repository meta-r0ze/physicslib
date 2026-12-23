"""Order test for the one-event CKM completion as a product of single-class rotations.

The event's three changes are the in-cycle change (class 0, s12), the other-wall change
(class 1, s13 with the phase) and the reference-wall change (class 2, s23). A product of the
three single-class unitaries is unitary to all orders. This script tries all six acting orders
with the PM moduli (s12 = pi/14, s13 = 1/(2Z + pi), |Vcb| = (pi + chi)/(Z - D pi), delta from the
removal corner) and prints |V| and J.

Result: the three orders in which class 0 acts before class 2 (the forward-composition order,
ParticleTransfer.EventTransfer.counted_event_corner, w = 0) agree with data (chi2 10-12); the three with
class 2 before class 0 put |Vub| near 0.011 (+36 sigma). |Vub| = s13 exactly only when class 0
acts first (0 -> 1 -> 2 is CKM.ckm). Within the allowed orders the place of class 1 moves J by at
most 2.6% (3.013e-5, 3.010e-5, 2.936e-5).
Reference values are comparison only, not inputs.
"""
import itertools
import math

import numpy as np

Z = 137.035999
pi = math.pi
s12 = pi / 14
s13 = 1 / (2 * Z + pi)
vcb = (pi + 2) / (Z - 4 * pi)
c13 = math.sqrt(1 - s13 ** 2)
s23 = vcb / c13
delta = math.acos(math.sqrt((1 - s12 ** 2) * (1 - s23 ** 2)) * s13 / (s12 * s23))


def rot(i, j, s, phase=0.0):
    c = math.sqrt(1 - s * s)
    m = np.eye(3, dtype=complex)
    m[i, i] = c
    m[j, j] = c
    m[i, j] = s * np.exp(-1j * phase)
    m[j, i] = -s * np.exp(1j * phase)
    return m


ROTS = {"12": rot(0, 1, s12), "13": rot(0, 2, s13, delta), "23": rot(1, 2, s23)}
DATA = {"ud": (.97367, .00032), "us": (.22431, .00085), "ub": (.00382, .0002),
        "cd": (.221, .004), "cs": (.975, .006), "cb": (.0408, .0014),
        "td": (.0086, .0002), "ts": (.0415, .0009), "tb": (1.014, .029)}
NAMES = [["ud", "us", "ub"], ["cd", "cs", "cb"], ["td", "ts", "tb"]]

for order in itertools.permutations(["12", "13", "23"]):
    v = ROTS[order[0]] @ ROTS[order[1]] @ ROTS[order[2]]  # rightmost acts first
    a = abs(v)
    chi2 = sum(((a[i, j] - DATA[NAMES[i][j]][0]) / DATA[NAMES[i][j]][1]) ** 2
               for i in range(3) for j in range(3))
    jarlskog = np.imag(v[0, 0] * v[1, 1] * np.conj(v[0, 1]) * np.conj(v[1, 0]))
    acting = " -> ".join(reversed(order))
    print(f"acting {acting}: |Vub|={a[0, 2]:.5f} |Vcb|={a[1, 2]:.5f} "
          f"|Vtd|={a[2, 0]:.5f} J={jarlskog:.3e} chi2={chi2:.1f}")
