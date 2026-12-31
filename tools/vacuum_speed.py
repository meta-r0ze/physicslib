#!/usr/bin/env python3
"""Does a turn of the filled waves keep the speed of light? (src/HadronAction/TurnSpeed.lean). By number, in units of the root of the price of a line.

1. A line that acts at once. The filled waves are those of tools/nucleon_wide.py. The turn is given a slope in time and one in place, and all waves
   answer to it together. This gives two numbers, a and b, and the speed is the root of b/a. Checks: a turn with no slope costs nothing, and with
   no hold the answer to a slope in place is a shift of all momenta, 1/p (exact for large p, where no small wave is read badly).
   The weight of a line, put in to first order in the speeds (C = 1/6), is tried too: does the filled state stay the least one?
2. Time and place alike. The usual sum for one quark in the waves of the links, with the part 1/q^4 for the line, cut off at mu, and the pull beside it.
   The strength of both is one function of the length (that of readers that fall with three kinds of quarks). mu is not derived, so it is varied.
   The decay constant is the usual sum, which leaves out a part. The size of the hold is summed up to 2 GeV.

The root of the price is taken as 440 MeV by hand. Asked for by the rows of the pion: 92 and 291 MeV, so the ratio 3.2, which has no unit.

    python3 tools/vacuum_speed.py
"""
import numpy as np
from scipy.interpolate import CubicSpline
import nucleon_wide as wide
L, S = wide.L, 440


def at_once(N, C=0.):
    p, f, own, knots = wide.vacuum(N, 0., 0., 10., "none"); scale = (1 + 2 * C)**.5  # a price that is larger by a factor moves all momenta by its root
    t = np.arange(1, N) / N; th = (np.arange(N) + .5) / N; k = L * th / (1 - th); P = p[:, None]; W = L / (1 - th)**2 / N * k * k / np.pi; dp = L / (1 - t)**2 / N
    a, b, pole = P**2 + k**2, 2 * P * k, (P**2 - k**2)**2; l = 2 * np.log((P + k) / abs(P - k))
    V0, V1, V2 = 2 / pole, (2 * a * b / pole - l) / b**2, (2 * a * a / pole - 2 * a * l / b + 2) / b**2
    h = CubicSpline(knots, np.concatenate([[np.pi / 2], f, [0]]))(th); s, c, s1, c1 = np.sin(f), np.cos(f), np.sin(h), np.cos(h); one = (W * V0).sum(1)
    read = np.array([CubicSpline(knots[1:], np.append(y, 0))(th) for y in np.eye(N - 1)]).T; shape = np.array([CubicSpline(t, y)(th) for y in np.eye(N - 1)]).T / k[:, None] * p
    zero = np.diag(own + one) - W * V0 @ read; less = (1 - 2 * C) / (1 + 2 * C)
    time = np.diag(own + less * one) - less * W * (np.outer(s, s1) * V0 + np.outer(c, c1) * V1) @ read
    def place(s, c, s1, c1): return np.linalg.solve(np.diag(p * c + (W * (np.outer(s, s1) * V0 + np.outer(c, c1) * V1)).sum(1)) - W * (np.outer(c, c1) * (V0 + V2) / 2 + np.outer(s, s1) * V1) @ shape, c)
    A = 3 / (2 * np.pi**2) * (dp * p * p * s * np.linalg.solve(time, s)).sum(); B = 3 / (2 * np.pi**2) * (dp * p * p * 2 / 3 * (1 / p - c * place(s, c, s1, c1))).sum()
    o = np.ones(N - 1); flat = place(0 * o, o, 0 * h, 0 * h + 1) * p; size = 3 / np.pi**2 * (dp * p * p * s).sum()
    return size * scale**3, A * scale**2, B * scale**2, abs(zero @ s).max() / abs((own + one) * s).max(), abs(flat[p > 5] - 1).max(), np.linalg.eigvals(time).real.min()


def alike(mu, line=1., n=200, m=260):
    b = 9.; z0 = 3 * b / (8 * np.pi); u, w = np.polynomial.legendre.leggauss(n); lo, hi = np.log(1e-3), np.log(60.); k = np.exp((hi - lo) / 2 * u + (hi + lo) / 2); w = w * (hi - lo) / 2 * k
    v, x = np.polynomial.legendre.leggauss(m); v = (v + 1) / 2; th = np.pi * v**3; ang = np.sin(th)**2 * x / 2 * np.pi * 3 * v * v; o = 2 * np.sin(th / 2)**2
    p, q = k[:, None, None], k[None, :, None]; d = (p - q)**2 + 2 * p * q * o + 1e-24; z = d / z0
    pull = 4 * np.pi / b * np.where(z < 1e-3, .5 - z / 12, 1 / np.log1p(z) - 1 / z); G = (line * 8 * np.pi / (d + mu * mu)**2 + 16 * np.pi / 3 * pull / d) * ang
    K = 4 * np.pi / (2 * np.pi)**4 * k**3 * w; KB = 3 * G.sum(-1) * K; KA = (G * (p * q * np.cos(th) + 2 * (p * (p - q) + p * q * o) * (q * (p - q) - p * q * o) / d)).sum(-1) * K / (k * k)[:, None]
    A, B = 1 + 0 * k, 1 / (1 + k * k)
    for _ in range(4000):
        D = k * k * A * A + B * B; A1, B1 = 1 + KA @ (A / D), KB @ (B / D); e = max(abs(A1 - A).max(), abs(B1 - B).max()); A, B = (A + A1) / 2, (B + B1) / 2
        if e < 1e-9: break
    M = B / A; D = k * k * A * A + B * B; c = 3 / (4 * np.pi**2) * 2 * k * w * k * k
    return (c * B / D)[k < 2000 / S].sum(), (c * M * (M - k * k / 2 * np.gradient(M, k * k)) / A / (k * k + M * M)**2).sum()**.5, M[0]


if __name__ == "__main__":
    for N in (80, 120, 160):
        size, a, b, zero, flat, low = at_once(N)
        print(f"at once, grid {N}: from time {S*a**.5:.0f} MeV, from place {S*b**.5:.0f}, speed {(b/a)**.5:.2f}; size {S*size**(1/3):.0f}, ratio {(size**(1/3))/a**.5:.1f}; checks {zero:.0e} {flat:.0e}; lowest {low:.2f}, with weight {at_once(N, 1/6)[-1]:.2f}", flush=True)
    for line in (1, 3, 4):
        for mu in (.1, .2, .3):
            size, f, hold = alike(mu, line); print(f"alike, line x{line}, mu {mu}: decay constant {S*f:.0f} MeV, size {S*size**(1/3):.0f}, ratio {size**(1/3)/f:.2f}, hold at rest {S*hold:.0f}", flush=True)
