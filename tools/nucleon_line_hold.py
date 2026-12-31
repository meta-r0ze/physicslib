#!/usr/bin/env python3
"""The join J of a quark if the price of a line is hold (src/HadronAction/EvenSplit.lean). No strength and no measured number goes in.

A quark with no hold of its own in smooth space, with the hold S(r) of a line. First S = r to a fixed middle. Then three quarks that make the line
themselves: S is the mean length of a line to another quark. Prints the bill, J, and the part of the bill that is line.

    python3 tools/nucleon_line_hold.py
"""
import numpy as np


def quark(S, Sh, r, rh, h):  # upper part on places r, lower part on places between them
    N = len(r); A = np.diag(1 / h - .5 / rh) + np.diag((-1 / h - .5 / rh)[1:], -1)
    w, v = np.linalg.eigh(np.block([[np.diag(S), A.T], [A, -np.diag(Sh)]])); k = np.argmax(w > 1e-6); return w[k], v[:N, k], v[N:, k]


def length(a, b): hi, lo = np.maximum.outer(a, b), np.minimum.outer(a, b); return hi + lo**2 / (3 * hi)


for N in (400, 800):
    h = 7 / N; r = np.arange(1, N + 1) * h; rh = r - h / 2; S, Sh = r, rh; e, u, v = quark(S, Sh, r, rh, h)
    print(f"{N}: fixed middle, bill {e:.4f} J {u@u-v@v:.4f} line {(u@(S*u)-v@(Sh*v))/e:.3f}")
    for _ in range(80):
        n, m = u * u, v * v; S1, S2 = length(r, r) @ n + length(r, rh) @ m, length(rh, r) @ n + length(rh, rh) @ m
        d = abs(S1 - S).max(); S = (S + S1) / 2; Sh = (Sh + S2) / 2; e, u, v = quark(S, Sh, r, rh, h)
        if d < 1e-8: break
    print(f"{N}: three quarks, bill of one {e:.4f} J {u@u-v@v:.4f}")
