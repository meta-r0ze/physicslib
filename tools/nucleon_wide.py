#!/usr/bin/env python3
"""The join J of a quark in a nucleon that is very many links wide (src/HadronAction/WideJoin.lean). No measured number goes in.

Smooth space, a line with the price 1 for a unit of length, and the bill of src/HadronAction/VacuumRoom.lean: tr K r + 1/2 sum V |r|^2 for each colour.
First the filled waves, at rest in this bill. A wave with the momentum p has the join s(p), and s is found by Newton steps. The double pole of
the line at equal momenta is taken as a principal value on two grids that lie between each other. A number added to V says nothing here.
Then one more wave for each colour, with the filled waves left as they are. Prints J, J with the motion of the middle taken out in a rough way
(two thirds of the square of the momentum), the size about the middle, and g_A with no pairs.

With Q there is a pull -Q/l between places. With "write" the hops write with the same strength Q: one hop reads the write of another across the way
(E8Transitions.SpinWrite). This changes the hold of the filled waves, and it gives a price for spins alike, so the gap to the Delta comes out too.
"late" has the time that the write needs to get there, "at_once" has not. The two are not the same, and the truth is not known to be either.
Q is taken up in steps, so that the state is the one that goes on from Q = 0.

With "line" there is no Q. The line has its weight across (src/E8Action/Link/LineWeight.lean): its two ends feel each other's motion, with the part C of its
price, and C is given in the place of Q. To first order in the speeds C = 1/6. A quark is fast, so this is no small number of the model.

    python3 tools/nucleon_wide.py [own hold of a quark] [Q] [cut of Q, 10] [write: none, at_once, late, line]
"""
import sys
import numpy as np
from scipy.interpolate import CubicSpline
L = .8


def vacuum(N, m, Q, cut, write, f=None):
    t = np.arange(1, N) / N; th = (np.arange(N) + .5) / N; p = L * t / (1 - t); k = L * th / (1 - th); wk = L / (1 - th)**2 / N; pp = p[:, None]
    a = pp**2 + k**2; b = 2 * pp * k; pole = (pp**2 - k**2)**2; l = 2 * np.log((pp + k) / abs(pp - k)); C0 = Q / 2 / (1 + a / cut**2)
    I0 = 2 / pole + C0 * l / b; I1 = (2 * a * b / pole - l) / b**2 + C0 * (a / b * l - 2) / b; still = I0
    if write != "none":  # q is the momentum that the link takes
        x, w = np.polynomial.legendre.leggauss(48); lo = abs(pp - k)[..., None]; hi = (pp + k)[..., None]; q = lo * (hi / lo)**((1 + x) / 2)
        X = (a[..., None] - q * q) / b[..., None]; dx = q * q * np.log(hi / lo) * w / b[..., None] * (q / (q + hi) if write == "late" else 1)
        I0 = I0 + 2 * C0 * (dx / q**2).sum(-1); I1 = I1 + 2 * C0 * (dx * (pp[..., None] - k[:, None] * X) * (pp[..., None] * X - k[:, None]) / q**4).sum(-1)
    W = wk * k * k / np.pi; knots = np.concatenate([[0], t, [1]]); between = lambda f, e: CubicSpline(knots, np.concatenate([[e], f, [0]]))(th)
    J = np.array([between(e, 0) for e in np.eye(N - 1)]).T; f = np.arctan2(.3, p) * np.exp(-p) if f is None else f
    for _ in range(300):
        h = between(f, np.pi / 2); s, c, S, C = np.sin(f)[:, None], np.cos(f)[:, None], np.sin(h), np.cos(h)
        g = (pp * s - m * c)[:, 0] - (W * (c * S * I0 - s * C * I1)).sum(1)
        D = np.diag((pp * c + m * s)[:, 0] + (W * (s * S * I0 + c * C * I1)).sum(1)) - (W * (c * C * I0 + s * S * I1)) @ J
        d = np.linalg.solve(D, g); d *= min(1, .2 / abs(d).max()); f = f - d
        if abs(d).max() < 1e-10: break
    h = between(f, np.pi / 2); s, c, S, C = np.sin(f)[:, None], np.cos(f)[:, None], np.sin(h), np.cos(h)
    return p, f, (pp * c + m * s)[:, 0] + (W * (s * S * I0 + c * C * I1 - still)).sum(1), knots


def quark(p, f, e, knots, Q, pairs, N=130, top=6.5, M=900, C=0):
    """pairs: the sum of the products of two spins, -3 for the nucleon, 3 for the Delta, 0 with no write."""
    dp = top / N; q = (np.arange(N) + .5) * dp; f = CubicSpline(knots, np.concatenate([[np.pi / 2], f, [0]]))(q / (q + L)); e = CubicSpline(p, e)(np.maximum(q, p[0]))
    s = np.sin(f); R = np.pi / dp; r = (np.arange(M) + .5) * R / M; X = np.outer(r, q); j0 = np.sin(X) / X; j1 = np.where(X < 1e-2, X / 3, (j0 - np.cos(X)) / X)
    w = np.sqrt(2 / np.pi * dp * R / M) * r[:, None]; up = w * j0 * q * np.sqrt((1 + s) / 2); low = w * j1 * q * np.sqrt((1 - s) / 2)
    hi, lo = np.maximum.outer(r, r), np.minimum.outer(r, r); line = hi + lo**2 / (3 * hi) - Q / hi; mag = 2 * (lo - lo**3 / (5 * hi**2)) if C else lo / hi**2; c = (C or Q) * pairs / 6
    y = q * np.exp(-q * q); y /= np.linalg.norm(y)
    for _ in range(3000):
        G, F = up @ y, low @ y; v = line @ (G * G + F * F); x = (up.T * (mag @ (2 * G * F))) @ low
        z = np.linalg.eigh(np.diag(e) + (up.T * v) @ up + (low.T * v) @ low + c * 4 / 9 * (x + x.T))[1][:, 0]; z *= np.sign(z @ y)
        d = np.linalg.norm(z - y); y = .6 * y + .4 * z; y /= np.linalg.norm(y)
        if d < 1e-8: break
    G, F = up @ y, low @ y; n = G * G + F * F; t = 2 * G * F; z = np.interp(q * 1.5**.5, q, y / q) * q
    return (y * y * e).sum() + n @ line @ n / 2 + c * 2 / 9 * t @ mag @ t, (y * y * s).sum(), (z * z * s).sum() / (z * z).sum(), (n @ r**2)**.5


if __name__ == "__main__":
    A = sys.argv[1:] + ["0", "0", "10", "none"][len(sys.argv) - 1:]; m, Q, cut = map(float, A[:3]); write = A[3]
    for N in (100, 140):
        f = None
        if write == "line":  # the filled waves see the price 1 + 2 C, and all momenta go with its root
            p, f, e, knots = vacuum(N, m, 0, cut, "none"); k = (1 + 2 * Q)**.5; g = CubicSpline(knots, np.concatenate([[np.pi / 2], f, [0]]))
            v = p, g(p / k / (p / k + L)), k * CubicSpline(p, e)(np.clip(p / k, p[0], p[-1])), knots
            a, J, Jin, size = quark(*v, 0, -3, top=8, C=Q); gap = 3 * (quark(*v, 0, 3, top=8, C=Q)[0] - a)
            print(f"grid {N}: J {J:.3f} size {size:.3f}; middle taken out: J {Jin:.3f} g_A {5/9*(1+2*Jin):.3f}; gap to the Delta {gap:.3f}, times the size {gap*size:.3f}", flush=True)
            continue
        for q in np.linspace(0, Q, 1 + int(np.ceil(abs(Q) / .1))) if write != "none" else [Q]: v = vacuum(N, m, q, cut, write, f); f = v[1]
        a, J, Jin, size = quark(*v, Q, -3 if write != "none" else 0); gap = 3 * (quark(*v, Q, 3)[0] - a) if write != "none" else 0
        print(f"grid {N}: J {J:.3f} size {size:.3f} g_A with no pairs {5/9*(1+2*J):.3f}; middle taken out: J {Jin:.3f} g_A {5/9*(1+2*Jin):.3f}; gap to the Delta {gap:.3f}, times the size {gap*size:.3f}", flush=True)
