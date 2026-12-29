"""A record is spread over many sites, and the sites have different free shares. What does it do? One line, matter with two walls, the rule of
E8Transitions.LoadedSite with N = f and b = 1/f: rest pays f at its site, a hop pays f at both ends. No measured number goes in.
1. A wide record at rest in a slope of f falls, since its parts turn at different rates. It falls 1 + mass / f times as fast as a light one would,
because rest and the even part of the hop stand at one matrix (E8Transitions.RestAndInertia). 2. The clock of the whole is the mean of f over the record."""
import numpy as np
from scipy.linalg import eigh


def total(f, mass):
    n = len(f)
    i = np.arange(n - 1)
    hop = f[:-1] * f[1:]
    step = np.zeros((n, n))
    step[i, i + 1] = hop
    move = (step - step.T) * -0.5j
    even = np.diag(mass * f + np.r_[hop, 0] / 2 + np.r_[0, hop] / 2) - (step + step.T) / 2
    return np.kron([[0, 1], [1, 0]], move) + np.kron([[1, 0], [0, -1]], even)


def packet(f, mass, x0, width, turn=0.):
    """A record in the upper wave, by the projector of the total."""
    n = len(f)
    x = np.arange(n)
    v = np.exp(-((x - x0) / (2 * width)) ** 2 + 1j * turn * x)
    w, u = eigh(total(f, mass))
    c = u.conj().T @ np.r_[v, 0 * v]
    c[w < 0] = 0
    return w, u, c / np.linalg.norm(c)


n, mass, x0 = 600, .3, 300
x = np.arange(n)
for width in (15, 30, 45):
    for slope in (2e-5, 4e-5):
        f = .9 - slope * (x - x0)
        w, u, c = packet(f, mass, x0, width)
        at = []
        for t in (0, 100, 200):
            d = np.abs((u @ (c * np.exp(-1j * w * t))).reshape(2, n)) ** 2
            at.append((d.sum(0) * x).sum())
        a = (at[2] - 2 * at[1] + at[0]) / 100**2
        # a clock and a light ray give: - (local light speed)^2 * slope of log f, light goes f^2 for each tick
        print(f"width {width}, slope {slope}: fall for each tick^2 {a:.3e}, from the change of the clock across it {f[x0]**4 * slope / f[x0]:.3e}, times 1 + mass / f {f[x0]**4 * slope / f[x0] * (1 + mass / f[x0]):.3e}")
dent = .9 - .2 * np.exp(-((x - x0) / 10.) ** 2)
for width in (5, 10, 20, 40):
    w, u, c = packet(dent, mass, x0, width)
    p = np.abs((u @ c).reshape(2, n)) ** 2
    print(f"record of width {width} in a dent of f: mean rate / mass {(np.abs(c)**2 * w).sum() / mass:.4f}, mean of f over it {(p.sum(0) * dent).sum():.4f}")
