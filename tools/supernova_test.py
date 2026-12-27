#!/usr/bin/env python3
"""Test the growth of E8 with the measured brightness of supernovae and with the measured ruler of the galaxies, without a fitted q0.

E8Transitions.LoadedLight: with matter that only pulls, the size distance D is a curve over y = (1 - (1+z)^-2) / 2 that does not bend up
as long as it grows (never_up), and once it has stopped to grow it does not grow again (falls_after). Past that place it may bend in any way.
So the best curve of this kind is found and compared with the standard model (flat, with a constant push, one free number).
The brightness of a source and the length of the ruler are free.
In the last test the ruler is compared along and across at each shift, so its length drops out (E8Transitions.Ruler).

The best curve is the best of all, and not of a sample. Only the values at the measured shifts count, so a knot at each of them is enough.
In log D the misfit is a convex square and the allowed values are a convex set, for each place of the top. So a point that fulfils the
conditions of a minimum is the lowest one. The script prints how well they are fulfilled, and goes through the places of the top.

The gap to the standard model is not a square of errors: the two are not nested, and the curve has many free numbers. With a third argument n
the script makes n skies from the best curve with the measured errors, fits both, and counts how often the gap is as large as the measured one.
There the top stays at one place and there are fewer knots. This makes the gap of the made skies larger, so the count is on the safe side.

Data, not in the repo. Pantheon+ (Brout et al. 2022), from github.com/PantheonPlusSH0ES/DataRelease, 4_DISTANCES_AND_COVAR:
Pantheon+SH0ES.dat and Pantheon+SH0ES_STAT+SYS.cov. Usage: supernova_test.py DATA COVARIANCE [n]. The ruler: DESI DR2, arXiv:2503.14738, table IV.
Needs numpy and scipy. Numerical; a comparison and not an input.
"""
import sys

import numpy as np
from scipy.optimize import minimize_scalar, nnls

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


class Supernovae:
    def __init__(self, data, covariance):
        rows = [line.split() for line in open(data)]
        col = {n: i for i, n in enumerate(rows[0])}
        z, zh, mag, cal = (np.array([float(r[col[n]]) for r in rows[1:]]) for n in ("zHD", "zHEL", "m_b_corr", "IS_CALIBRATOR"))
        cov = np.fromfile(covariance, sep="\n")
        n = int(cov[0])
        keep = (z > 0.01) & (cal == 0)
        self.cov = cov[1:].reshape(n, n)[np.ix_(keep, keep)]
        self.z, zh = z[keep], zh[keep]
        inv = np.linalg.inv(self.cov)
        side = inv.sum(0)
        inv = (inv + inv.T) / 2
        self.weight = inv - np.outer(side, side) / side.sum()  # the common brightness is free
        self.base = mag[keep] - 5 * np.log10((1 + self.z) * (1 + zh))
        self.y, self.at = np.unique((1 - (1 + self.z) ** -2) / 2, return_inverse=True)
        self.half = np.linalg.cholesky(inv).T
        self.gather = self.half @ np.eye(len(self.y))[self.at]

    def chi(self, size, base=None):
        r = (self.base if base is None else base) - 5 * np.log10(size)
        return r @ self.weight @ r

    def model(self, m, model, base=None):
        return self.chi(curve(*model(m), self.z) / (1 + self.z), base)

    def pulled(self, top, base=None, knots=None, rounds=60, small=1e-3):
        """The best curve that grows and does not bend up as far as y[top], and does not grow after it.
        The common brightness is in the scale of D. Each round solves the linear problem at the last curve, with weights >= 0.
        Returns the misfit, the curve at y, and how far the conditions of a minimum are missed."""
        base = self.base if base is None else base
        knots = self.y[: top + 1] if knots is None else knots
        part = np.minimum(self.y[: top + 1, None], knots[None, :])
        part, m, n, unit = part / part.max(0), len(knots), len(self.y), 5 / np.log(10)

        def log_size(x):
            d = part @ x[:m]
            return d, np.concatenate([np.log(d), np.log(d[-1]) - np.cumsum(x[m:])])

        def misfit(x):
            r = self.half @ (base - unit * log_size(x)[1][self.at])
            return r, r @ r

        x = np.zeros(m + n - 1 - top)
        x[m // 2] = x[m - 1] = 10 ** (np.median(base - 5 * np.log10(self.y[self.at])) / 5) * self.y[top] / 2
        r, v = misfit(x)
        for _ in range(rounds):
            d = log_size(x)[0]
            slope = np.zeros((n, len(x)))
            slope[: top + 1, :m] = part / d[:, None]
            slope[top + 1 :, :m] = slope[top, :m]
            slope[top + 1 :, m:] = -np.tri(n - 1 - top)
            slope = unit * (self.gather @ slope)
            g = -2 * slope.T @ r
            missed = max(np.abs(x * g).max(), -(g / np.maximum(np.sqrt((slope**2).sum(0)), 1e-30)).min())
            if missed < small:
                break
            new, step = nnls(slope, r + slope @ x, maxiter=30 * len(x))[0], 1.0
            while step > 1e-6:
                t = x + step * (new - x)
                rt, vt = misfit(t)
                if vt < v:
                    break
                step /= 2
            if step <= 1e-6:
                break
            x, r, v = t, rt, vt
        return v, np.exp(log_size(x)[1]), missed

    def best_pulled(self):
        """Over all places of the top. Below some place the misfit only rises; the search ends when it is 30 above the best."""
        best, still, worst = None, None, 0.0
        for top in range(len(self.y) - 1, 0, -1):
            v, d, missed = self.pulled(top)
            still = v if still is None else still
            worst = max(worst, missed)
            if best is None or v < best[0]:
                best = (v, d, missed, top)
            if v > best[0] + 30:
                return best, still, worst
        return best, still, worst

    def mocks(self, n, best, gap):
        _, d, _, top = best
        slope = np.diff(np.concatenate([[0], d[: top + 1]])) / np.diff(np.concatenate([[0], self.y[: top + 1]]))
        bends = self.y[:top][slope[:-1] - slope[1:] > 1e-6]
        knots = np.unique(np.concatenate([bends, np.quantile(self.y[: top + 1], np.linspace(0.03, 0.97, 18)), [self.y[top]]]))
        rng, root = np.random.default_rng(1), np.linalg.cholesky(self.cov)
        gaps = []
        for _ in range(n):
            base = 5 * np.log10(d[self.at]) + root @ rng.standard_normal(len(self.z))
            s = minimize_scalar(lambda m: self.model(m, standard, base), bounds=(0, 1), method="bounded", options=dict(xatol=1e-3)).fun
            gaps.append(self.pulled(top, base, knots, 60, 0.01)[0] - s)
        gaps = np.array(gaps)
        print(f"{n} skies made from the best curve: gap {gaps.mean():.1f} +- {gaps.std():.1f}, largest {gaps.max():.1f}. As large as the measured {gap:.1f}: {(gaps >= gap).sum()}")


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
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    sky = Supernovae(*sys.argv[1:3])
    for name, f, count in (("supernovae", sky.model, len(sky.z)), ("ruler", ruler, 13), ("ruler with no length", ruler_free, 6)):
        s, e = best(f, standard), best(f, loaded)
        print(f"{name}: {count} numbers. chi2: standard {s[0]:.1f} (matter {s[1]:.2f}), empty E8 sky {f(0.0, loaded):.1f}, even matter {e[0]:.1f} (matter {e[1]:.2f})")
    found, grows, worst = sky.best_pulled()
    print(f"supernovae, best of every sky in which matter only pulls: {found[0]:.1f}, with the widest place at z = {(1 - 2 * sky.y[found[3]]) ** -0.5 - 1:.2f}. If D grows all the way: {grows:.1f}")
    print(f"the conditions of a minimum are missed by {found[2]:.0e} for the best and {worst:.0e} at most for all places of the top")
    if len(sys.argv) == 4:
        sky.mocks(int(sys.argv[3]), found, found[0] - best(sky.model, standard)[0])


if __name__ == "__main__":
    main()
