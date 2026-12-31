#!/usr/bin/env python3
"""The join J of a quark in a nucleon that is very many links wide (src/HadronAction/WideJoin.lean). No measured number goes in.

Smooth space, a line with the price 1 for a unit of length, and the bill of src/HadronAction/VacuumRoom.lean: tr K r + 1/2 sum V |r|^2 for each colour.
First the filled waves, at rest in this bill. A wave with the momentum p has the join s(p), and s is found by Newton steps. The double pole of
the line at equal momenta is taken as a principal value on two grids that lie between each other. A number added to V says nothing here.
Then one more wave for each colour, all three alike, with the filled waves left as they are. Prints its bill, J, J with the motion of the
middle taken out in a rough way (two thirds of the square of the momentum), the size about the middle, and g_A with no pairs.

    python3 tools/nucleon_wide.py [own hold of a quark] [Q for an attraction -Q/l] [cut of Q]
"""
import sys
import numpy as np
from scipy.interpolate import CubicSpline
L = .8


def vacuum(N, m, Q, cut):
    t = np.arange(1, N) / N; th = (np.arange(N) + .5) / N; p = L * t / (1 - t); k = L * th / (1 - th); wk = L / (1 - th)**2 / N
    a = p[:, None]**2 + k**2; b = 2 * p[:, None] * k; pole = (p[:, None]**2 - k**2)**2; l = 2 * np.log((p[:, None] + k) / abs(p[:, None] - k))
    q = Q / 2 / (1 + a / cut**2)
    I0 = 2 / pole + q * l / b; I1 = (2 * a * b / pole - l) / b**2 + q * (a / b * l - 2) / b; W = wk * k * k / np.pi
    knots = np.concatenate([[0], t, [1]]); between = lambda f, e: CubicSpline(knots, np.concatenate([[e], f, [0]]))(th)
    J = np.array([between(e, 0) for e in np.eye(N - 1)]).T; f = np.arctan2(.3, p) * np.exp(-p)
    for _ in range(200):
        h = between(f, np.pi / 2); s, c, S, C = np.sin(f)[:, None], np.cos(f)[:, None], np.sin(h), np.cos(h)
        g = (p[:, None] * s - m * c)[:, 0] - (W * (c * S * I0 - s * C * I1)).sum(1)
        D = np.diag((p[:, None] * c + m * s)[:, 0] + (W * (s * S * I0 + c * C * I1)).sum(1)) - (W * (c * C * I0 + s * S * I1)) @ J
        d = np.linalg.solve(D, g); d *= min(1, .3 / abs(d).max()); f = f - d
        if abs(d).max() < 1e-11: break
    h = between(f, np.pi / 2); s, c, S, C = np.sin(f)[:, None], np.cos(f)[:, None], np.sin(h), np.cos(h)
    return p, f, (p[:, None] * c + m * s)[:, 0] + (W * (s * S * I0 + c * C * I1 - I0)).sum(1), knots


def quark(p, f, e, knots, Q, N=160, top=8, M=1200):
    dp = top / N; q = (np.arange(N) + .5) * dp; f = CubicSpline(knots, np.concatenate([[np.pi / 2], f, [0]]))(q / (q + L)); e = CubicSpline(p, e)(np.maximum(q, p[0]))
    s = np.sin(f); R = np.pi / dp; r = (np.arange(M) + .5) * R / M; X = np.outer(r, q); j0 = np.sin(X) / X; j1 = np.where(X < 1e-2, X / 3, (j0 - np.cos(X)) / X)
    w = np.sqrt(2 / np.pi * dp * R / M) * r[:, None]; up = w * j0 * q * np.sqrt((1 + s) / 2); low = w * j1 * q * np.sqrt((1 - s) / 2)
    hi, lo = np.maximum.outer(r, r), np.minimum.outer(r, r); line = hi + lo**2 / (3 * hi) - Q / hi
    y = q * np.exp(-q * q); y /= np.linalg.norm(y)
    for _ in range(2000):
        n = (up @ y)**2 + (low @ y)**2; v = line @ n; z = np.linalg.eigh(np.diag(e) + (up.T * v) @ up + (low.T * v) @ low)[1][:, 0]; z *= np.sign(z @ y)
        d = np.linalg.norm(z - y); y = y + z; y /= np.linalg.norm(y)
        if d < 1e-9: break
    n = (up @ y)**2 + (low @ y)**2; z = np.interp(q * 1.5**.5, q, y / q) * q
    return (y * y * e).sum() + n @ line @ n / 2, (y * y * s).sum(), (z * z * s).sum() / (z * z).sum(), (n @ r**2)**.5


if __name__ == "__main__":
    A = [float(x) for x in sys.argv[1:]] + [0, 0, 10][len(sys.argv) - 1:]
    for N in (120, 200):
        bill, J, Jin, size = quark(*vacuum(N, *A), A[1])
        print(f"grid {N}: bill of a quark {bill:.4f} J {J:.4f} size {size:.3f} g_A with no pairs {5/9*(1+2*J):.4f}; middle taken out: J {Jin:.3f} g_A {5/9*(1+2*Jin):.3f}", flush=True)
