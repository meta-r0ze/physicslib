#!/usr/bin/env python3
"""How far does one quark go from the other two, on the silent links?

Used by src/HadronAction (Orbit). The other two stay at one place. The quark has the rate of a hop on the twelve
silent roots (E8Transitions.RootHop: motion, lift) with the price 1 for a hop and the mass m. Each silent link
between it and the others costs s, also in prices of a hop. Only the upper waves are taken, and the spin of the
quark is left out. The lattice has N^3 places and closes on itself.

Usage: python3 tools/quark_orbit.py [N]
"""
import sys
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

SIX = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, -1, 0], [1, 0, -1], [0, 1, -1]])  # in the basis below
BASIS = np.array([[1, 1, 0], [1, 0, 1], [0, 1, 1]])


def orbit(N, m, s):
    k = 2 * np.pi * np.stack(np.meshgrid(*[np.fft.fftfreq(N)] * 3, indexing="ij"), -1)
    turn = k @ SIX.T
    lift = m + (2 * (1 - np.cos(turn))).sum(-1)
    motion = 2 * np.sin(turn) @ (SIX @ BASIS) / np.sqrt(2)
    rate = np.sqrt((motion ** 2).sum(-1) + lift ** 2)
    n = np.stack(np.meshgrid(*[np.fft.fftfreq(N, 1 / N)] * 3, indexing="ij"), -1) @ BASIS
    a = np.abs(n)
    far = np.maximum(a.max(-1), a.sum(-1) / 2)  # least number of silent links
    H = lambda v: (np.fft.ifftn(rate * np.fft.fftn(v.reshape(N, N, N))).real + s * far * v.reshape(N, N, N)).ravel()
    e, v = eigsh(LinearOperator((N ** 3,) * 2, matvec=H, dtype=float), k=1, which="SA", tol=1e-9)
    p = v[:, 0].reshape(N, N, N) ** 2
    return e[0], (p * far).sum(), p[0, 0, 0], p[far >= N / 2 - 1].sum()


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 28
    print("     s     m   least rate   mean links   at the same place   weight at the edge")
    for m in (0.0, 0.1):
        for s in (0.05, 0.13, 0.3, 1, 3, 8, 15, 30):
            print("%6.2f %5.1f %12.3f %12.2f %19.3f %20.1e" % ((s, m) + orbit(N, m, s)))
