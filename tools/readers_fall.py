#!/usr/bin/env python3
"""How many sets of readers are left when links are put together? By number (src/E8Action/Link/Grouped.lean, `light_stays`). No measured number goes in.

A step puts m links together to one (m = 3, the least odd number, E8Action.OddBlock). The readers of m^2 parallel cells are put on one of them,
and then m^2 cells in a row go to one, which takes the colour of each kind to the power m^2. This is the rule of Migdal and Kadanoff. It is a rule of
thumb and no proof: it is exact in two directions, and for weak light. After a step the weight is no longer one of n sets, so the n printed is the one
with the same mean colour of a cell.

    python3 tools/readers_fall.py [n ...]
"""
import sys
import numpy as np
from scipy.optimize import brentq
G = 240; TOP = 16; M2 = 9
a = 2 * np.pi * np.arange(G) / G; q1, q2 = np.meshgrid(a, a); th = [q1, q2, -(q1 + q2)]
z = [np.exp(1j * t) for t in th]
haar = abs((z[0] - z[1]) * (z[1] - z[2]) * (z[2] - z[0]))**2; haar /= haar.sum()
tr = sum(z).real
det = lambda l: sum(s * z[0]**l[p[0]] * z[1]**l[p[1]] * z[2]**l[p[2]] for s, p in ((1, (0, 1, 2)), (1, (1, 2, 0)), (1, (2, 0, 1)), (-1, (0, 2, 1)), (-1, (1, 0, 2)), (-1, (2, 1, 0))))
base = det((2, 1, 0)); ok = abs(base) > 1e-9
KINDS = [(p, q) for p in range(TOP) for q in range(TOP - p)]
chi = {}
for p, q in KINDS:
    c = np.zeros_like(base); d = det((p + q + 2, q + 1, 0)); c[ok] = d[ok] / base[ok]; chi[p, q] = c
dim = lambda p, q: (p + 1) * (q + 1) * (p + q + 2) / 2


def step(logf):
    f = np.exp(M2 * (logf - logf.max()))
    c = {k: (haar * f * chi[k].conj()).sum().real / dim(*k) for k in KINDS}
    g = sum(dim(*k)**2 * (c[k] / c[0, 0])**M2 * (chi[k] / dim(*k)) for k in KINDS).real
    return np.log(np.maximum(g, 1e-300))


def colour(logf):
    f = np.exp(logf - logf[haar > 0].max()); return (haar * f * tr).sum() / (haar * f).sum() / 3


def sets(u): return brentq(lambda n: colour(n / 2 * tr) - u, 1e-6, 60)


if __name__ == "__main__":
    for n in map(float, sys.argv[1:] or [4, 8]):
        logf, row = n / 2 * tr, [n]
        for k in range(40):
            logf = step(logf); row.append(sets(colour(logf)))
            if row[-1] < 1: break
        print("n", n, "after each step of three:", " ".join("%.2f" % r for r in row))
