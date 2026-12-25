"""Numerical look, not a proof: two pairs of light, each held by itself (E8Action.PairHold), near each other.

Prints the part that lands on one slot in one tick. Exclusion makes this part nothing, so it is lost (E8Action.SharedWave).
A slot is a middle and a state of the pair. Distances are in units of the middle, two units for one hop.
"""
from collections import defaultdict
import numpy as np

alpha = [np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]], complex),
         np.array([[0, -1j, 0, 0], [1j, 0, 0, 0], [0, 0, 0, 1j], [0, 0, -1j, 0]]),
         np.diag([1, -1, -1, 1]).astype(complex)]
beta = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2)).astype(complex)
side = 1j * beta @ np.diag([1, 1, -1, -1])
tilt = [1j * (g / (6 * 2**.5) * beta + h / (2 * 6**.5) * side) for g, h in ((2, 0), (-1, 1), (-1, -1))]
ticks = [(s * np.eye(3, dtype=int)[j], np.eye(4) / 6 + s * alpha[j] / (2 * 3**.5) + tilt[j]) for j in range(3) for s in (1, -1)]
assert np.allclose(sum(m for _, m in ticks), np.eye(4))

held = defaultdict(lambda: np.zeros((16, 16), complex))
for r, a in ticks:
    for s, b in ticks:
        held[tuple(r + s)] += np.kron(a, b)

start = np.eye(16)[0]
for d in ((2, 0, 0), (1, 1, 0), (2, 2, 0), (1, 1, 2), (4, 0, 0), (6, 0, 0)):
    one = {c: m @ start for c, m in held.items()}
    two = {tuple(np.add(c, d)): m @ start for c, m in held.items()}
    same = [c for c in one if c in two]
    lost = sum(2 * (abs(one[c] * two[c]) ** 2).sum() for c in same)
    print(d, f"{lost / (1 + abs(sum(np.vdot(one[c], two[c]) for c in same)) ** 2):.4f}")
