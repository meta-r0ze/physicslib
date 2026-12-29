"""The neutron in one pulse with its products, by number, against the law of HadronTransitions.NeutronRate.

One state and products of a dense set of bills. The part that is left at the time tau / f^2 should go to
exp(-2 pi phaseFactor(E0) tau) as the coupling f goes to zero. The proton stands, and there is no Coulomb pull.
Units of the electron mass. No measured input: E0 is the difference of the rows of the neutron and the proton.
"""
import numpy as np

E0, A, B = 2.5309886, 4.0, 3.0  # the neutron less the proton, and the top of the electron and of the neutrino


def density(x, m=4000):
    w = 1 + (A - 1) * (np.arange(m) + 0.5) / m
    k = x[:, None] - w
    return (np.sqrt(w**2 - 1) * w * k**2 * ((k >= 0) & (k <= B))).sum(1) * (A - 1) / m


def phase_factor(e):
    s = np.sqrt(e**2 - 1)
    return s * (2 * e**4 - 9 * e**2 - 8) / 60 + e / 4 * np.log(e + s)


def left(f, taus, n=3000, dt=0.04):
    dx = (A + B - 1) / n
    x = 1 + (np.arange(n) + 0.5) * dx
    g = f * np.sqrt(density(x) * dx)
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
    print(f"density of the products at the bill of the neutron {density(np.array([E0]))[0]:.4f}, phase factor {phase_factor(E0):.4f}")
    print("left at tau =", *taus)
    for f in (0.04, 0.02, 0.01):
        print(f"  f = {f}:", *(f"{v:.4f}" for v in left(f, taus)))
    print("  the law: ", *(f"{np.exp(-2 * np.pi * phase_factor(E0) * t):.4f}" for t in taus))
