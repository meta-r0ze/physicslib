#!/usr/bin/env python3
"""Test the growth of E8 with the measured brightness of supernovae and with the measured ruler of the galaxies, without a fitted q0.

E8Transitions.LoadedLight: with matter that only pulls, the size distance D is a curve over y = (1 - (1+z)^-2) / 2 that never bends up
(bends_down), and no light is fainter than in an empty sky (not_fainter). So the best curve of this kind is found and compared with the
standard model (flat, with a constant push, one free number). The brightness of a source and the length of the ruler are free.
In the last test the ruler is compared along and across at each shift, so its length drops out (E8Transitions.Ruler).

Data, not in the repo. Pantheon+ (Brout et al. 2022), from github.com/PantheonPlusSH0ES/DataRelease, 4_DISTANCES_AND_COVAR:
Pantheon+SH0ES.dat and Pantheon+SH0ES_STAT+SYS.cov. Usage: supernova_test.py DATA COVARIANCE. The ruler: DESI DR2, arXiv:2503.14738, table IV.
Needs numpy and scipy. Numerical; a comparison and not an input.
"""
import sys

import numpy as np
from scipy.optimize import minimize, minimize_scalar

X = np.linspace(0, 2.5, 5001)


def curve(rate, bend, z):
    """The distance across, for the rate as a function of z and the share of curvature."""
    e = 1 / rate(X)
    c = np.interp(z, X, np.concatenate([[0], np.cumsum((e[1:] + e[:-1]) / 2 * np.diff(X))]))
    return c if bend < 1e-9 else np.sinh(np.sqrt(bend) * c) / np.sqrt(bend)


def standard(m):
    return (lambda x: np.sqrt(m * (1 + x) ** 3 + 1 - m)), 0.0


def loaded(m):
    return (lambda x: np.sqrt(m * (1 + x) ** 3 + (1 - m) * (1 + x) ** 2)), 1 - m


def supernovae(data, covariance):
    rows = [line.split() for line in open(data)]
    col = {n: i for i, n in enumerate(rows[0])}
    z, zh, mag, cal = (np.array([float(r[col[n]]) for r in rows[1:]]) for n in ("zHD", "zHEL", "m_b_corr", "IS_CALIBRATOR"))
    cov = np.fromfile(covariance, sep="\n")
    n = int(cov[0])
    keep = (z > 0.01) & (cal == 0)
    inv = np.linalg.inv(cov[1:].reshape(n, n)[np.ix_(keep, keep)])
    z, zh, mag = z[keep], zh[keep], mag[keep]
    one = np.ones(len(z))
    s, inv1 = one @ inv @ one, inv @ one

    def chi(across):
        r = mag - 5 * np.log10((1 + zh) * across)
        return r @ inv @ r - (r @ inv1) ** 2 / s

    y = (1 - (1 + z) ** -2) / 2
    knots = np.append(np.quantile(y, np.linspace(0.02, 0.98, 40)), 0.5)
    basis = np.minimum(y[:, None], knots[None, :])  # sums of these with weights >= 0 are the curves that never bend up

    def free(p):
        w = np.exp(p)
        d = basis @ w
        r = mag - 5 * np.log10((1 + z) * (1 + zh) * d)
        a, k = inv @ r, (r @ inv1) / s
        return r @ a - k * k * s, (-2 * (a - k * inv1) * (5 / np.log(10) / d)) @ basis * w

    starts = (np.full(len(knots), -3.0), np.append(np.full(len(knots) - 1, -8.0), 0))
    any_load = min(minimize(free, p, jac=True, method="L-BFGS-B", bounds=[(-25, 5)] * len(knots), options=dict(maxiter=5000, maxfun=20000, ftol=1e-13)).fun for p in starts)
    return len(z), (lambda m, model: chi(curve(*model(m), z))), any_load


# z, across, error, along, error, correlation; the first is the mean of the three directions
RULER = [(0.510, 13.588, 0.167, 21.863, 0.425, -0.459), (0.706, 17.351, 0.177, 19.455, 0.330, -0.404), (0.934, 21.576, 0.152, 17.641, 0.193, -0.416),
         (1.321, 27.601, 0.318, 14.176, 0.221, -0.434), (1.484, 30.512, 0.760, 12.817, 0.516, -0.500), (2.330, 38.988, 0.531, 8.632, 0.101, -0.431)]


def ruler(m, model):
    rate, bend = model(m)
    at = lambda z: float(curve(rate, bend, z))
    a, y, inv = [(0.295 * at(0.295) ** 2 / rate(0.295)) ** (1 / 3)], [7.942], [np.array([[1 / 0.075**2]])]
    for z, across, da, along, dh, c in RULER:
        a += [at(z), 1 / rate(z)]
        y += [across, along]
        inv.append(np.linalg.inv(np.array([[da**2, c * da * dh], [c * da * dh, dh**2]])))
    full, i = np.zeros((len(y), len(y))), 0
    for b in inv:
        full[i : i + len(b), i : i + len(b)] = b
        i += len(b)
    a, y = np.array(a), np.array(y)
    r = y - (a @ full @ y) / (a @ full @ a) * a
    return r @ full @ r


def ruler_free(m, model):
    """Along over across, at each shift by itself."""
    rate, bend = model(m)
    total = 0.0
    for z, across, da, along, dh, c in RULER:
        f = across / along
        e = f * np.sqrt((da / across) ** 2 + (dh / along) ** 2 - 2 * c * da * dh / (across * along))
        total += ((f - float(curve(rate, bend, z) * rate(z))) / e) ** 2
    return total


def best(f, model):
    r = minimize_scalar(lambda m: f(m, model), bounds=(0, 0.6), method="bounded", options=dict(xatol=1e-4))
    return min((r.fun, r.x), (f(0.0, model), 0.0)) if model is loaded else (r.fun, r.x)


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    n, sn, any_load = supernovae(*sys.argv[1:])
    for name, f, count in (("supernovae", sn, n), ("ruler", ruler, 13), ("ruler with no length", ruler_free, 6)):
        s, e = best(f, standard), best(f, loaded)
        print(f"{name}: {count} numbers. chi2: standard {s[0]:.1f} (matter {s[1]:.2f}), empty E8 sky {f(0.0, loaded):.1f}, even matter {e[0]:.1f} (matter {e[1]:.2f})")
    print(f"supernovae, best of every sky in which matter only pulls: {any_load:.1f}")


if __name__ == "__main__":
    main()
