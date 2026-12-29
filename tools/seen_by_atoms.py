"""The ratio along over across of E8Transitions.SeenByAtoms against six measured ones: F = H(K) * integral of dK / H.
With two arguments, DATA and COVARIANCE of Pantheon+ (see tools/supernova_test.py), the same skies against the supernovae too. A growth that only
slows is one whose way does not bend up over log K (SeenByAtoms.distance_bound is the case from now to one source). So the best of all is found, with a
knot at each shift. The brightness is free. Data of the ruler: DESI DR2, arXiv:2503.14738, table IV. A comparison and not an input. Needs numpy and scipy."""
import sys

import numpy as np
from scipy.optimize import minimize

from supernova_test import RULER, Supernovae, curve, standard

at = np.array([r[0] for r in RULER]) + 1
seen = np.array([r[1] / r[3] for r in RULER])
wrong = np.array([a / b * np.sqrt((da / a) ** 2 + (db / b) ** 2 - 2 * c * da * db / a / b) for _, a, da, b, db, c in RULER])
K = np.linspace(1, 3.4, 4801)


def ratio(rate):
    h = rate(K)
    way = np.concatenate([[0], np.cumsum((1 / h[1:] + 1 / h[:-1]) / 2 * np.diff(K))])
    return np.interp(at, K, h * way)


def miss(rate):
    return (((ratio(rate) - seen) / wrong) ** 2).sum()


def best(fun, starts):
    return min((minimize(fun, s, method="Powell", options=dict(maxiter=6000, xtol=1e-6, ftol=1e-9)) for s in starts), key=lambda r: r.fun)


def loads(p):
    return lambda k: k * np.sqrt(1 + abs(p[0]) * k + abs(p[1]) * k**2)


def slows(p):  # H / K goes up with K, in ten pieces
    return lambda k: k * np.interp(k, np.linspace(1, 3.4, 11), np.exp(np.concatenate([[0], np.cumsum(np.abs(p))])))


if __name__ == "__main__":
    lines = at * np.log(at)
    print("shift    ", at - 1)
    print("measured ", np.round(seen, 3), "+-", np.round(wrong, 3))
    print("K log K  ", np.round(lines, 3), " miss", round((((lines - seen) / wrong) ** 2).sum(), 2))
    r = best(lambda p: miss(loads(p)), [[.1, .1], [0, .05], [1, 0]])
    print("lines with kept matter and light, best", np.round(ratio(loads(r.x)), 3), " miss", round(r.fun, 2))
    r = best(lambda p: miss(slows(p)), [np.full(10, .01), np.full(10, .05)])
    low = (np.minimum((seen - lines) / wrong, 0) ** 2).sum()
    print("any growth that only slows, best", np.round(ratio(slows(r.x)), 3), " miss", round(r.fun, 2), ", and never below", round(low, 2))
    if len(sys.argv) > 2:
        sky = Supernovae(*sys.argv[1:3])
        flat = lambda rate: sky.model(0, lambda _: (lambda z: rate(1 + z), 0.0))
        print(f"supernovae, {len(sky.z)}: coasting {flat(lambda k: k):.1f}")
        r = best(lambda p: flat(loads(p)), [[.1, .1], [.01, 0]])
        print(f"lines with kept matter and light, best {r.fun:.1f} at {np.abs(r.x)}")
        r = minimize(lambda p: sky.model(np.clip(p[0], 0, 1), standard), [.3], method="Nelder-Mead")
        print(f"law with a push, matter {r.x[0]:.3f}: {r.fun:.1f}")
        k = np.exp(-0.5 * np.log(1 - 2 * sky.y))  # from (1 - K^-2) / 2 back to K
        sky.y = np.log(k)
        v, d, missed = sky.pulled(len(sky.y) - 1, base=sky.base + 5 * np.log10(1 + sky.z))
        print(f"any growth that only slows, the best of all {v:.1f} (conditions missed by {missed:.1e})")
