#!/usr/bin/env python3
"""Reach of the exact ordered pass, and what a change of the root order changes. Numerical check only.

usage: python3 tools/pass_reach.py
"""
import random
import numpy as np
from serial_curvature import DATA, RATES, W, I8, link, symbol, expi, onsite, hamiltonian


def one_pass(data, m0, k, tau, split=False):
    u, h = I8.astype(complex), 0.5 if split else 1.0
    turn = lambda a, d: np.cos(RATES[a] * tau * h) * I8 - 1j * np.sin(RATES[a] * tau * h) * symbol(d, k)
    for a, d in data:
        u = u @ turn(a, d)
    u = u @ expi(onsite(m0), tau)
    for a, d in reversed(data) if split else ():
        u = u @ turn(a, d)
    return u


def coefficients(data, m0, tau):
    """The pass as a sum over displacements."""
    out = {(0, 0, 0): I8.astype(complex)}
    for a, d in data:
        c, th, new = link(d), -RATES[a] * tau, {}
        parts = ((0, 0, 0), np.cos(th) * I8), (tuple(d), 1j * np.sin(th) * c), (tuple(-x for x in d), 1j * np.sin(th) * c.conj().T)
        for x, p in out.items():
            for y, q in parts:
                z = tuple(i + j for i, j in zip(x, y))
                new[z] = new.get(z, 0) + p @ q
        out = new
    return {z: p @ expi(onsite(m0), tau) for z, p in out.items()}


def reach(data, axis):
    """Greatest power of e^{ik} in the pass, other momenta zero. Each step part is divided by its small sine, so no small number is lost."""
    out = {0: I8.astype(complex)}
    for a, d in data:
        c, th, n, new = link(d), -RATES[a], d[axis], {}
        parts = [(0, np.cos(th) * I8 + 1j * np.sin(th) * (c + c.conj().T))] if n == 0 else [(0, np.cos(th) * I8), (n, c), (-n, c.conj().T)]
        for x, p in out.items():
            for y, q in parts:
                new[x + y] = new.get(x + y, 0) + p @ q
        out = new
    return max(z for z, p in out.items() if np.linalg.norm(p) > 1e-9)


def levels(data, m0, k, tau, split=False):
    return np.sort(abs(np.angle(np.linalg.eigvals(one_pass(data, m0, k, tau, split)))))[:4] / tau


def curvature(data, m0, n, tau, split=False, h=0.04):
    n = np.array(n, float) / np.linalg.norm(n)
    f = lambda s: (levels(data, m0, s * n, tau, split) ** 2).mean()
    g = lambda s: ((f(s) + f(-s)) / 2 - f(0)) / s**2
    return (4 * g(h / 2) - g(h)) / 3


def coin_for(tau, phase, lo, hi):
    """Coin with the given light phase for each unit of the argument, from cos phi = cos Wt cos st + (m/s) sin Wt sin st."""
    def light(m):
        s = np.sqrt(m * m + 0.25)
        return np.cos(W * tau) * np.cos(s * tau) + m / s * np.sin(W * tau) * np.sin(s * tau) - np.cos((phase + 0.5) * tau)
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if light(lo) * light(mid) > 0 else (lo, mid)
    return lo


def main():
    print("greatest reach along x, y, z:", [reach(DATA, a) for a in range(3)])
    for tau in (1 / 43, 1.0):
        c = coefficients(DATA, 1.0, tau)
        far = sum(np.linalg.norm(p) ** 2 for z, p in c.items() if max(map(abs, z)) > 1) / 8
        print("tau %.4f  size at 1, 2, 3 steps along x:" % tau, *["%.6g" % np.linalg.norm(c[(n, 0, 0)]) for n in (1, 2, 3)], " weight beyond one step on an axis %.3g" % far)
    k = np.array([0.7, -0.4, 1.1])
    for tau in (0.02, 0.01):
        print("tau", tau, " error / tau^2, ordered %.3f" % (np.linalg.norm(one_pass(DATA, 1.0, k, tau) - expi(hamiltonian(1.0, k), tau), 2) / tau**2),
              " error / tau^3, split %.3f" % (np.linalg.norm(one_pass(DATA, 1.0, k, tau, True) - expi(hamiltonian(1.0, k), tau), 2) / tau**3))
    random.seed(1)
    ways = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))
    for passes in (43, 2, 1):
        tau = 1 / passes
        zero = coin_for(tau, 0.0, 1.5, 2.7 if passes > 1 else 2.2)
        print("\npasses in a refresh: %d.  coin without mass %.4f" % (passes, zero))
        for name, m0 in (("coin 1", 1.0), ("coin without mass", zero)):
            show = lambda d, s=False: " ".join("%.4f" % curvature(d, m0, n, tau, s) for n in ways)
            print("  %-18s rest %.4f  c^2 on x y z xyz: ordered" % (name, levels(DATA, m0, 0 * k, tau).mean()), show(DATA), "| split", show(DATA, True))
            rows = []
            for _ in range(200):
                d = DATA[:]
                random.shuffle(d)
                rows.append([levels(d, m0, 0 * k, tau).mean()] + [curvature(d, m0, n, tau) for n in ways[:3]])
            rows = np.array(rows)
            gap = np.ptp(rows[:, 1:], axis=1)
            print("  200 random orders: spread of rest %.1e, c^2 from %.4f to %.4f, difference between axes from %.1e to %.1e" % (np.ptp(rows[:, 0]), rows[:, 1:].min(), rows[:, 1:].max(), gap.min(), gap.max()))


if __name__ == "__main__":
    main()
