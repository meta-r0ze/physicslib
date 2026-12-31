#!/usr/bin/env python3
"""Is the gap to the Delta booked twice in the pion cloud (src/HadronTransitions/PionCloud.lean)? By number, no new input.

9/2 lines is a difference of two masses, so the cloud is in it already. The model of tools/nucleon_cloud_exact.py puts it in as the gap
without a cloud. Here the pull of the cloud on the N and on the Delta is found to second order (the Delta above its threshold by the principal
value), then the gap without a cloud that gives 9/2 lines with one, and g_A with it.

    python3 tools/nucleon_cloud_gap.py
"""
import math, pathlib, sys
import numpy as np
from scipy.optimize import brentq
tool = pathlib.Path(__file__).resolve().parent / "nucleon_cloud_exact.py"
sys.argv = [str(tool), "3", "3", "4.5"]
exec(tool.read_text().split("if __name__")[0].replace("__file__", repr(str(tool))))
PHYS = GAP
one_state = {"N": np.nonzero(~isD)[0], "D": np.nonzero(isD)[0]}
cnt = {A_ + B_: sum((abs((Q.conj().T @ G[k] @ Q)[np.ix_(J, [I[0]])])**2).sum() for k in G) for A_, I in one_state.items() for B_, J in one_state.items()}


def pulls(a, gap):
    ks = np.linspace(1e-2, 40 * hbarc / a, 40000); dk = ks[1] - ks[0]
    kk = np.linspace(1e-2, 40 * hbarc / a, 1600)
    S = np.interp(ks, kk, np.array([s2avg(k, a) for k in kk])); om = np.sqrt(ks**2 + mpi**2)
    w = kap / (4 * np.pi**2) * ks**4 * S / om
    up = lambda d: (w / (om + d)).sum() * dk
    def down(d):
        if d <= mpi: return (w / (om - d)).sum() * dk
        k0 = math.sqrt(d * d - mpi * mpi); h = w * (om + d); h0 = np.interp(k0, ks, h)
        part = (h - h0) / (ks**2 - k0**2); part[np.abs(ks - k0) < dk] = 0
        return part.sum() * dk + h0 / (2 * k0) * math.log((ks[-1] - k0) / (ks[-1] + k0))
    return -(cnt["NN"] * up(0) + cnt["ND"] * up(gap)), -(cnt["DD"] * up(0) + cnt["DN"] * down(gap))


a = .701
for b in (0, 100, 200, 300, PHYS):
    n, d = pulls(a, b); print("gap without cloud %5.1f: N %.1f, Delta %.1f, gap with cloud %.1f MeV" % (b, n, d, b + d - n))
bare = brentq(lambda b: b + pulls(a, b)[1] - pulls(a, b)[0] - PHYS, 0, PHYS)
for g in (PHYS, bare):
    diagD = np.array([g if isD[i] else 0. for o, i in st])
    x = brentq(lambda a: solve(a)[2] - .841, .5, .9, xtol=2e-4)
    print("gap without cloud %.1f MeV: a %.4f fm, g_A %.4f" % (g, x, solve(x)[0]))
