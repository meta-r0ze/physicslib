"""How far is the number on a link spread in the vacuum? By number, not a proof (E8Transitions.Write).

The links are the twelve silent hops, with the price e n^2/2 for a number n and b (1 - cos flux) for a triangle.
For small phases each wave is an oscillator with the rate sqrt(e b L), L an eigenvalue of the triangles.
The prices are those of E8Transitions.OneNumber.prices for the strength a (in units of a hop): e = 32 sqrt2 pi a, b = sqrt2/(pi a).
The whole numbers show up in a mean by a part of the size exp(-2 pi^2 <n^2>).
"""
import itertools
import numpy as np

six = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
S = np.array(six, float)


def link(v):
    return (six.index(v), 1) if v in six else (six.index(tuple(-x for x in v)), -1)


roots = [tuple(s * x for x in v) for v in six for s in (1, -1)]
tri = {}
for u in roots:
    for v in roots:
        w = tuple(-a - c for a, c in zip(u, v))
        if w in roots:
            corners = [np.zeros(3), np.array(u), np.array(u) + np.array(v)]
            low = min(tuple(c) for c in corners)
            key = frozenset(tuple(c - np.array(low)) for c in corners)
            tri.setdefault(key, (corners, (u, v, w)))
tri = list(tri.values())


def triangles(k):
    C = np.zeros((len(tri), 6), complex)
    for i, (corners, steps) in enumerate(tri):
        for start, step in zip(corners, steps):
            j, s = link(step)
            at = start if s == 1 else start + np.array(step)
            C[i, j] += s * np.exp(1j * k @ at)
    return np.linalg.eigvalsh(C.conj().T @ C)


print("triangles at a place", len(tri), " rates at k = 1 along x:", np.round(triangles(np.array([1.0, 0, 0])), 6), " 4(1 - cos(1/2)) =", round(4 * (1 - np.cos(.5)), 6))
L = 12
rng = 2 * np.pi * (np.arange(L) + .5) / L
root = np.mean([np.sqrt(np.clip(triangles(np.array(k)), 0, None)).sum() for k in itertools.product(rng, repeat=3)]) / 6
for name, a in [("1/137.036", 1 / 137.036), ("1/20", .05), ("1/5", .2), ("1", 1.)]:
    e, b = 32 * np.sqrt(2) * np.pi * a, np.sqrt(2) / (np.pi * a)
    n2 = np.sqrt(e * b) * root / (2 * e)
    print(f"strength {name}: <n^2> on a link {n2:.3f}, the whole numbers show by exp(-2 pi^2 <n^2>) = {np.exp(-2 * np.pi ** 2 * n2):.1e}")
