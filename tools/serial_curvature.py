#!/usr/bin/env python3
"""Eigenphase of the exact ordered serial tick (RefreshCost.serialTick) near rest.

The tick is the product of the 24 root factors at full angle, in the order of WilsonRoots.rootData, and the
on-site factor. No approximation by a Hamiltonian is used. Numerical check only: nothing in src reads this.

usage: python3 tools/serial_curvature.py
"""
import numpy as np

R2 = np.sqrt(2)
RATES = (1 / 12, 1 / 12, R2 / 12)
W = 1 + R2
DATA = [(0, (0, 0, -1)), (0, (0, -1, 0)), (0, (-1, 0, 0)), (0, (1, 0, 0)), (0, (0, 1, 0)), (0, (0, 0, 1)),
        (1, (0, 0, -1)), (1, (0, -1, 0)), (1, (-1, 0, 0)), (1, (1, 0, 0)), (1, (0, 1, 0)), (1, (0, 0, 1)),
        (2, (0, -1, -1)), (2, (-1, 0, -1)), (2, (-1, -1, 0)), (2, (1, 0, -1)), (2, (0, 1, -1)), (2, (1, -1, 0)),
        (2, (-1, 1, 0)), (2, (0, -1, 1)), (2, (-1, 0, 1)), (2, (1, 1, 0)), (2, (1, 0, 1)), (2, (0, 1, 1))]
BETA = np.array([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]], complex)
GAMMA = np.diag([1, 1, -1, -1]).astype(complex)
ALPHA = [np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]], complex),
         np.array([[0, -1j, 0, 0], [1j, 0, 0, 0], [0, 0, 0, 1j], [0, 0, -1j, 0]]),
         np.diag([1, -1, -1, 1]).astype(complex)]
I8 = np.eye(8)


def blocks(a, b, c, d):
    return np.block([[a, b], [c, d]])


def link(d):
    n = np.array(d) / np.linalg.norm(d)
    c = BETA / 2 + 0.5j * sum(x * a for x, a in zip(n, ALPHA))
    return blocks(c, 0 * c, 0 * c, c)


def onsite(m0):
    plus, minus = (np.eye(4) + GAMMA) / 2, (np.eye(4) - GAMMA) / 2
    return blocks(-m0 * BETA, -BETA @ plus, -BETA @ minus, -m0 * BETA)


def expi(h, t):
    e, v = np.linalg.eigh(h)
    return (v * np.exp(-1j * t * e)) @ v.conj().T


def symbol(d, k):
    c = link(d)
    s = np.exp(1j * np.dot(d, k)) * c
    return s + s.conj().T


def tick(m0, k, tau):
    u = I8.astype(complex)
    for kind, d in DATA:
        s, th = symbol(d, k), -RATES[kind] * tau
        u = u @ (np.cos(th) * s @ s + 1j * np.sin(th) * s + I8 - s @ s)
    return u @ expi(onsite(m0), tau)


def hamiltonian(m0, k):
    return sum(RATES[a] * symbol(d, k) for a, d in DATA) + onsite(m0)


def light(m0, k, tau, exact=True):
    """The sizes of the light levels, as phase divided by tau. They come in pairs."""
    if exact:
        e = -np.angle(np.linalg.eigvals(tick(m0, k, tau))) / tau
    else:
        e = np.linalg.eigvalsh(hamiltonian(m0, k))
    return np.sort(abs(e))[1:4:2]


def curvature(m0, n, tau, exact=True, h=0.05):
    """c^2 in E^2 = gap^2 + c^2 k^2, for the mean of the two levels."""
    n = np.array(n, float) / np.linalg.norm(n)
    e0 = (light(m0, 0 * n, tau, exact) ** 2).mean()
    f = lambda s: ((light(m0, s * n, tau, exact) ** 2).mean() + (light(m0, -s * n, tau, exact) ** 2).mean()) / 2 - e0
    return (4 * f(h / 2) / (h / 2) ** 2 - f(h) / h ** 2) / 3


def main():
    tau = 1 / 43
    print("exact c^2 at coin 1, Hamiltonian: (1 - 2 sqrt 2)/9 =", (1 - 2 * R2) / 9)
    one, many = tick(1.0, np.zeros(3), 1.0), np.linalg.matrix_power(tick(1.0, np.zeros(3), tau), 43)
    phase = lambda u: np.sort(abs(np.angle(np.linalg.eigvals(u))))[::4]
    print("one refresh at coin 1, light and heavy phase: one pass with argument 1", phase(one), " 43 passes with argument 1/43", phase(many))
    for name, m0, t in (("coin 1, tick 1/43", 1.0, tau), ("coin 1, one pass with argument 1", 1.0, 1.0), ("Wilson coin 1 + sqrt 2, tick 1/43", W, tau),
                        ("gap 1/43, tick 1 (hop units)", W - np.sqrt(44) / 43, 1.0)):
        print(name, " rest levels", light(m0, np.zeros(3), t), " Hamiltonian", light(m0, np.zeros(3), t, False))
        for n in ((1, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)):
            print("   direction", n, " c^2 on the tick %.5f" % curvature(m0, n, t), " on the Hamiltonian %.5f" % curvature(m0, n, t, False))


if __name__ == "__main__":
    main()
