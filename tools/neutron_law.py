"""The neutron in one pulse with its products, by number, against the law of HadronTransitions.NeutronRate.

One state and products of a dense set of bills. The part that is left at the time tau / f^2 should go to
exp(-2 pi F tau) as the coupling f goes to zero, with F the phase integral. The proton stands. Once with a free
electron, and once with the pull of the proton (PulledWave.height).
Units of the electron mass. No measured input: E0 is the difference of the rows of the neutron and the proton.
"""
import numpy as np

ALPHA = 1 / 137.0359992  # the impedance value of the repo
E0, A, B = 2.5309886, 4.0, 3.0  # the neutron less the proton, and the top of the electron and of the neutrino


def density(x, pull, m=4000):
    w = 1 + (A - 1) * (np.arange(m) + 0.5) / m
    k = x[:, None] - w
    y = 2 * np.pi * ALPHA * w / np.sqrt(w**2 - 1)
    height = y / (1 - np.exp(-y)) if pull else 1.0
    return (height * np.sqrt(w**2 - 1) * w * k**2 * ((k >= 0) & (k <= B))).sum(1) * (A - 1) / m


def left(f, taus, pull, n=3000, dt=0.04):
    dx = (A + B - 1) / n
    x = 1 + (np.arange(n) + 0.5) * dx
    g = f * np.sqrt(density(x, pull) * dx)
    size = np.sqrt((g**2).sum())
    g = g / size
    co, si = np.cos(size * dt), np.sin(size * dt)
    turn = np.exp(-1j * (x - E0) * dt)
    a, c, out, t = 1 + 0j, np.zeros(n, complex), [], 0
    for tau in taus:
        while t < round(tau / f**2 / dt):
            p = g @ c
            a, c = co * a - 1j * si * p, (c + ((co - 1) * p - 1j * si * a) * g) * turn
            t += 1
        out.append(abs(a) ** 2)
    return out


if __name__ == "__main__":
    taus = [0.05, 0.1, 0.2]
    print("left at tau =", *taus)
    for pull in (False, True):
        size = density(np.array([E0]), pull, 400000)[0]
        print("with the pull" if pull else "free electron", f"phase integral {size:.5f}")
        for f in (0.04, 0.02, 0.01):
            print(f"  f = {f}:", *(f"{v:.4f}" for v in left(f, taus, pull)))
        print("  the law: ", *(f"{np.exp(-2 * np.pi * size * t):.4f}" for t in taus))
