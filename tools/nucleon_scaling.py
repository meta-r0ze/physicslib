#!/usr/bin/env python3
"""How wide is a nucleon in links, and what is its mass times its size? By number, no measured number goes in.

Three quarks with no mass on the silent links, as in tools/whole_moves.py: upper waves only, a price s for each link of the shortest
net that joins them, no price of a flip. For each s: the rate at rest (its zero is that no hop and no link cost nothing), the root mean
square distance of a quark from the middle, their product, and the spin that a quark keeps, (1 + 2 <W/E>) / 3.
The rows ask for 4 for the mass times the size (HadronConstants.CompositeMasses.protonRadius_value).
The lattice closes on itself with N places along each direction, so a wide state feels its size. No bound is certified.

    python3 tools/nucleon_scaling.py N s [s ...]
"""
import sys
import numpy as np
from scipy.fft import fftn, ifftn
from scipy.sparse.csgraph import shortest_path
from scipy.sparse.linalg import LinearOperator, eigsh
N = int(sys.argv[1]); D = (N,) * 3; V = N**3; t = 1 / (4 * 2**.5)
six = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, -1, 0], [1, 0, -1], [0, 1, -1]]); B = np.array([[1, 1, 0], [1, 0, 1], [0, 1, 1]])
x = np.indices(D).reshape(3, V).T
idx = lambda z: np.ravel_multi_index(tuple((z % N).T), D)
from scipy.sparse import csr_matrix
nb = np.concatenate([idx(x + e * d) for d in six for e in (1, -1)])
one = shortest_path(csr_matrix((np.ones(12 * V), (np.tile(np.arange(V), 12), nb)), shape=(V, V)), unweighted=True, indices=0).astype(np.int16)
dist = np.array([one[idx(x - x[j])] for j in range(V)])
links = np.full((V, V), 99, np.int16)
for j in range(V): np.minimum(links, dist[j][:, None] + dist[j][None] + dist[j, 0], out=links)
u = 2 * np.pi * x @ six.T / N
P = 2 * np.sin(u) @ (six @ B) / 2**.5; W = 2 * (1 - np.cos(u)).sum(-1); E = np.sqrt((P * P).sum(-1) + W * W)
minus = idx(-(x[:, None] + x[None]).reshape(-1, 3)).reshape(V, V)
kin = (t * (E[:, None] + E[None] + E[minus])).reshape(D + D)
near = np.array([np.array(e) for e in np.ndindex(3, 3, 3)]) - 1


def place(z):  # the nearest copy of a place on the closed lattice
    z = z % N
    c = np.stack([(z + N * e) @ B - 0 * z for e in -np.array(list(np.ndindex(2, 2, 2)))], 0)
    k = (c**2).sum(-1).argmin(0)
    return np.take_along_axis(c, k[None, ..., None], 0)[0]


# squared distances of the three pairs give the size about the middle
own = (place(x)**2).sum(-1)
r2 = (own[:, None] + own[None] + np.array([own[idx(x[j] - x)] for j in range(V)])) / 9
keep = (1 + 2 * np.where(E > 1e-9, W / np.where(E > 1e-9, E, 1), 0)) / 3
for s in map(float, sys.argv[2:]):
    pot = s * links
    H = lambda v: (ifftn(fftn(v.reshape(D + D), workers=2) * kin, workers=2).real.reshape(V, V) + pot * v.reshape(V, V)).ravel()
    v0 = np.exp(-links.astype(float) * min(1, s)).ravel()
    e, v = eigsh(LinearOperator((V * V,) * 2, matvec=H, dtype=float), v0=v0, k=1, which="SA", tol=1e-7, ncv=16)
    pr = v[:, 0].reshape(V, V)**2; r = (pr * r2).sum()**.5
    w = (abs(fftn(v[:, 0].reshape(D + D), workers=2))**2).reshape(V, V).sum(1); w /= w.sum()
    print(f"N {N} s {s:.2f}: rate {e[0]:.4f} together {pr[0, 0]:.3f} links {(pr * links).sum():.2f} size {r:.3f} rate*size {e[0] * r:.3f} spin kept {w @ keep:.4f}", flush=True)
