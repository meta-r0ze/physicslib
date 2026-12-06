#!/usr/bin/env python3
"""Are the wire's three slots FC's three tiers? (PMAction TODO, Fermion mode.) numpy only.

Wire M = diag(s,k,k)(delta + cyc(1,1,1))diag(s,1,1) on the resonance delta = -1, k = alpha/2.
At the resonance delta + cyc is singular, so the spectrum is (0, ~sqrt(2) k, ~s):
  slot 0 is a zero mode (FC tier 0: the unit; the wire needs a lift for it),
  slot 1 is set by k (FC tier 1), slot 2 by s (FC tier 2).
Result: s fitted to m_mu/m_tau equals the value from FC's own rows (tau/mu), and no tier price
(provisions 1, 1 + sigma Delta, 1 + sigma Delta + chi Delta^2) gives it. Slot 0 is exactly zero,
so mu/e needs a lift (the old "floor"), which is FC's tier-0 unit. The wire relabels FC's tiers;
it derives neither ratio. Its diagonal weights come from FC's rows; the wire carries only the mixing.
"""
import numpy as np, math
a = 1/137.035999; k = a/2
sig, chi, Dl = 5, 2, 43
P = [1, 1 + sig*Dl, 1 + sig*Dl + chi*Dl**2]
mu, tau = 206.7682722, 3477.36          # FC rows (e8p), electron units

def M(s):
    X = -np.eye(3); X[1, 0] += 1; X[2, 1] += 1; X[0, 2] += 1
    return np.diag([s, k, k]) @ X @ np.diag([s, 1, 1])
def sv(s): return np.sort(np.linalg.svd(M(s), compute_uv=False))
def fit(r23, lo=0.02, hi=1.0):
    f = lambda s: sv(s)[1]/sv(s)[2] - r23
    for _ in range(200):
        m = math.sqrt(lo*hi)
        if (f(m) > 0) == (f(lo) > 0): lo = m
        else: hi = m
    return math.sqrt(lo*hi)

s_data, s_fc = fit(0.0595), fit(mu/tau)
w = sv(s_fc)
print(f"spectrum at s_fc: {w}  (zero mode, sqrt(2)k = {math.sqrt(2)*k:.6f}, s = {s_fc:.6f})")
print(f"s from data m_mu/m_tau = {s_data:.5f};  s from FC rows tau/mu = {s_fc:.5f}")
print(f"s if tier 2/tier 1 were the provision ratio P2/P1: {fit(P[1]/P[2]):.5f}")
print(f"slot 0 / slot 2 = {w[0]/w[2]:.1e} (zero mode); FC needs 1/tau = {1/tau:.3e}")
