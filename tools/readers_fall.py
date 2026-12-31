#!/usr/bin/env python3
"""How many sets of readers are left when links are put together? By number (src/E8Action/Link/Grouped.lean, ColourFall.lean). No measured number goes in.

A step puts m links together to one (m = 3, the least odd number, E8Action.OddBlock). The readers of m^2 parallel cells are put on one of them,
and then m^2 cells in a row go to one, which takes the colour of each kind to the power m^2. This is the rule of Migdal and Kadanoff. It is a rule of
thumb and no proof: it is exact in two directions, and for weak light. After a step the weight is no longer one of n sets, so the n printed is the one
with the same mean colour of a cell.

All kinds that fit on the grid are kept, so starts up to 40 sets are right with G = 256.

    python3 tools/readers_fall.py [n ...]
"""
import sys
import numpy as np
from scipy.optimize import brentq
G = 256; M2 = 9
a = 2 * np.pi * np.arange(G) / G; q1, q2 = np.meshgrid(a, a, indexing="ij")
z = [np.exp(1j * t) for t in (q1, q2, -(q1 + q2))]
D = (z[0] - z[1]) * (z[1] - z[2]) * (z[0] - z[2]); haar = abs(D)**2; ok = haar > 1e-12; tr = sum(z).real
f = np.fft.fftfreq(G, 1 / G).round().astype(int); L1, L2 = np.meshgrid(f, f, indexing="ij")
P, Q = L1 - L2 - 1, L2 - 1; dom = (P >= 0) & (Q >= 0) & (L1 < G // 2 - 1); dim = np.where(dom, (P + 1) * (Q + 1) * (P + Q + 2) / 2, 1)


def step(lf):
    c = np.fft.fft2(D * np.exp(M2 * (lf - lf.max()))).real / G**2      # each kind once, by the antisymmetric sums
    u = np.clip(np.where(dom, c / dim / c[2, 1], 0), 0, None)
    C = dim * u**M2; g = np.zeros((G, G))
    for i, j in np.argwhere(dom & (C * dim > 1e-14 * (C * dim).max())):
        l = (L1[i, j], L2[i, j], 0)
        for s, p in ((1, (0, 1, 2)), (1, (1, 2, 0)), (1, (2, 0, 1)), (-1, (0, 2, 1)), (-1, (1, 0, 2)), (-1, (2, 1, 0))):
            g[(l[p[0]] - l[p[2]]) % G, (l[p[1]] - l[p[2]]) % G] += s * C[i, j]
    A = np.fft.ifft2(g) * G**2; out = np.full((G, G), -700.); v = (A[ok] / D[ok]).real
    out[ok] = np.log(np.maximum(v / v.max(), 1e-300)); return out


def colour(lf):
    w = np.exp(lf - lf[ok].max()) * haar; return (w * tr).sum() / w.sum() / 3


def sets(u): return brentq(lambda n: colour(n / 2 * tr) - u, 1e-6, 200)


if __name__ == "__main__":
    for n in map(float, sys.argv[1:] or [4, 8]):
        lf, row = n / 2 * tr, [n]
        for k in range(40 if n < 15 else 8):
            lf = step(lf); row.append(sets(colour(lf)))
            if row[-1] < 1: break
        print("n", n, "after each step of three:", " ".join("%.3f" % r for r in row), flush=True)
