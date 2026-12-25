"""Numerical look, not a proof: how far the ticks of E8 go in each direction (E8Transitions.Reach).

The places of the ticks are those of E8Transitions.TickSpeeds.speeds: rest, half a hop along all three axes, one hop along one axis.
"""
import numpy as np

steps = np.array([s * np.eye(3)[j] for j in range(3) for s in (1, -1)] + [np.array(v) - .5 for v in np.ndindex(2, 2, 2)])
rng = np.random.default_rng(0)
n = rng.normal(size=(400000, 3))
n /= np.linalg.norm(n, axis=1)[:, None]
reach = (n @ steps.T).max(1)
print(f"hops for each tick: least {reach.min():.4f}, mean {reach.mean():.4f}, most {reach.max():.4f}")
t = np.linspace(0, 2 * np.pi, 721)[:-1]
most = 0
for m in np.vstack([np.eye(3), n[:4000]]):
    u = np.cross(m, [.3, .5, .8]); u /= np.linalg.norm(u); w = np.cross(m, u)
    d = np.outer(np.cos(t), u) + np.outer(np.sin(t), w)
    most = max(most, (d @ steps.T).max(1).mean() * np.pi)
print(f"widest loop in a plane: edge = {most:.4f} times its largest width, for 43 ticks {43 * most:.1f}; a disk: {np.pi:.4f}, {43 * np.pi:.1f}")
