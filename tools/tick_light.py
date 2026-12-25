"""Numerical look, not a proof: the rule of E8Action.TickLight, a phase and a rate on each link along an axis.

1. The largest growth of a wave in one tick, for a few prices g.
2. At g = 1/3: the difference between the cone of light and that of matter (E8Action.ForwardStep), over random waves.
3. At g = 1/3: the mean square rate after a kick at one place. The grid of waves leaves out the shortest one, as an endless lattice does.
"""
import numpy as np


def tick(K, g):
    s = 2j * np.sin(K / 2)
    curl = np.array([[0, -s[2], s[1]], [s[2], 0, -s[0]], [-s[1], s[0], 0]])
    one, no = np.eye(3), np.zeros((3, 3))
    return np.block([[one, no], [-g * (curl.conj().T @ curl), one]]) @ np.block([[one, one], [no, one]])


rng = np.random.default_rng(3)
waves = np.vstack([rng.uniform(-np.pi, np.pi, (4000, 3)), np.full((1, 3), .999 * np.pi)])
for g in (.30, 1 / 3, .34, .36):
    print(f"g = {g:.4f}  largest growth {max(abs(np.linalg.eigvals(tick(K, g))).max() for K in waves):.6f}")
gap = 0
for K in waves:
    w = abs(np.angle(np.linalg.eigvals(tick(K, 1 / 3)))).max()
    gap = max(gap, abs(np.cos(w) - np.cos(K).mean()))
print(f"cone of light less cone of matter: {gap:.1e}")
for N in (24, 48, 96):
    k = 2 * np.pi * (np.arange(N) + .5) / N
    x = sum(np.meshgrid(*[np.sin(k / 2) ** 2] * 3, indexing="ij")) / 3
    w = 2 * np.arcsin(np.sqrt(x))
    print(N, [round(float(((np.cos((n + .5) * w) / np.cos(w / 2)) ** 2).mean()), 3) for n in (1, 10, 100, 1000)])
