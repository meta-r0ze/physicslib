"""An even sky with the law of shares (`E8Transitions.EvenDepth`) against the measured supernovae and the ruler of the galaxies.

The clock goes as exp(-3 y) and the size as exp(-5 y) / y, with y = c / tau. The amount of the load, y now, is the one free number.
law of small ripples: the check that the ratio 3 : 5 solves it. With h = (alpha U U + beta P) / tau in flat space, all second differences by symbols.
If the ruler of the galaxies may change, `needed` prints the length (in the size of the sky) that the data ask for at each shift, against the first one.
Data as in supernova_test.py. Usage: share_sky.py DATA COVARIANCE. With no arguments only the check is done. Numerical; a comparison and not an input.
"""
import sys

import numpy as np
import sympy as sp

import supernova_test as test


def check():
    x = sp.symbols("t x y z", positive=True)
    tau = sp.sqrt(x[0] ** 2 - x[1] ** 2 - x[2] ** 2 - x[3] ** 2)
    eta, low = sp.diag(-1, 1, 1, 1), [-x[0] / tau, x[1] / tau, x[2] / tau, x[3] / tau]
    bar = sp.Matrix(4, 4, lambda i, j: (3 * low[i] * low[j] - 2 * (eta[i, j] + low[i] * low[j])) / tau)
    at = {x[0]: sp.Rational(7, 3), x[1]: sp.Rational(1, 2), x[2]: sp.Rational(1, 3), x[3]: sp.Rational(1, 5)}
    flow = [sum(eta[m, m] * sp.diff(bar[m, j], x[m]) for m in range(4)).subs(at) for j in range(4)]
    wave = sp.Matrix(4, 4, lambda i, j: sum(eta[m, m] * sp.diff(bar[i, j], x[m], 2) for m in range(4)).subs(at))
    source = sp.Matrix(4, 4, lambda i, j: (low[i] * low[j] / tau**3).subs(at))
    ratio = sp.simplify(wave[0, 0] / source[0, 0])
    print("flow kept:", all(sp.simplify(f) == 0 for f in flow), "| the wave rule gives the load times", ratio, "in each entry:", sp.simplify(wave - ratio * source) == sp.zeros(4))


def speed(y):
    return (1 + 5 * y) * np.exp(-2 * y)


def model(now):
    if now < 1e-9:
        return test.loaded(0.0)
    y = np.geomspace(now * 0.999, now * 50, 200000)
    size = lambda y: np.exp(-5 * y) / y
    rate = (speed(y) / size(y)) / (speed(now) / size(now))
    z = size(now) / size(y) - 1
    return (lambda t: np.interp(t, z, rate)), 1 / speed(now) ** 2


def needed(now, sky):
    rate, bend = sky(now)
    out = [(0.295, (0.295 * float(test.curve(rate, bend, 0.295)) ** 2 / float(rate(0.295))) ** (1 / 3) / 7.942, 0.075 / 7.942)]
    for z, across, da, along, dh, c in test.RULER:
        w = np.linalg.inv(np.array([[da**2, c * da * dh], [c * da * dh, dh**2]]))
        v = np.array([float(test.curve(rate, bend, z)), 1 / float(rate(z))])
        k = v @ w @ np.array([across, along]) / (v @ w @ v)
        out.append((z, 1 / k, (v @ w @ v) ** -0.5 / k))
    return ", ".join(f"{z:.2f}: {length / out[0][1]:.3f} +- {length / out[0][1] * miss:.3f}" for z, length, miss in out)


def main():
    check()
    if len(sys.argv) != 3:
        return
    sky = test.Supernovae(*sys.argv[1:3])
    for name, f in (("supernovae", sky.model), ("ruler", test.ruler), ("ruler with no length", test.ruler_free)):
        s = test.best(f, test.standard)
        g = np.concatenate([[0], np.geomspace(0.005, 1.2, 120)])
        v = [f(y, model) for y in g]
        i = int(np.argmin(v))
        print(f"{name}: standard {s[0]:.1f}, empty sky {v[0]:.1f}, best with the law of shares {v[i]:.1f} at the depth y = {g[i]:.3f}, and the other tests there:", ", ".join(f"{k(g[i], model):.0f}" for k in (sky.model, test.ruler, test.ruler_free)))
    print("the length of the ruler that is asked for, by shift. Law of shares at its best without a length:", needed(0.6, model))
    print("standard model:", needed(0.298, test.standard))


if __name__ == "__main__":
    main()
