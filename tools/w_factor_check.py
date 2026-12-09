#!/usr/bin/env python3
"""W-propagator factor of a V-A three-body decay with one massive charged daughter (check tool).

Parent mass m (set to 1), charged daughter mass md, two massless neutrinos k (from the parent's
current) and kbar (from the daughter's current). The W transfer is q = p - k = pd + kbar, y = q^2/m^2.
Dalitz invariants: s1 = (pd + kbar)^2 = q^2, s2 = (k + kbar)^2, s3 = (pd + k)^2,
s1 + s2 + s3 = m^2 + md^2. Contact weight (p.kbar)(pd.k) = (m^2 - s3)(s3 - md^2)/4, flat in (s1, s2);
for fixed s1, s2 runs over [0, (s1 - md^2)(m^2 - s1)/s1].

Prints
* m1 = E[y] over the contact spectrum (3/10 at md = 0): the first-order W factor is 1 + 2 eps m1,
  eps = m^2/M_W^2 (WPropagator.transverse_bounds);
* L = the longitudinal (q^mu q^nu / M_W^2) term relative to the transverse rate, to first order:
  interference -(m^2 md^2/M_W^2) <s2> / <(s1+s2-md^2)(m^2-s1-s2)> and the square
  (m md/M_W^2)^2 <(p.k)(pd.kbar)>/(4 <(p.kbar)(pd.k)>).
All inputs are E8 values (rows and tree M_W). Usage: w_factor_check.py
"""
import math

def moments(md2, n=200000):
    # integrate over s1 in [md2, 1] with Simpson; inner s2 integrals in closed form
    def inner(s1):
        smax = (s1 - md2) * (1 - s1) / s1
        A = s1 - md2          # m^2 - s3 = s1 + s2 - md2 = A + u
        B = 1 - s1            # s3 - md2 = 1 - s1 - s2 = B - u
        u = smax
        w = A * B * u + (B - A) * u**2 / 2 - u**3 / 3          # int (A+u)(B-u) du
        s2m = u**2 / 2                                          # int u du
        # (p.k)(pd.kbar): p.k = (1 - s1)/2 = B/2 ; pd.kbar = (s1 - md2)/2 = A/2 (constant in u)
        lsq = A * B * u
        return w, s2m, lsq
    a, b = md2, 1.0
    h = (b - a) / n
    S = [0.0, 0.0, 0.0, 0.0]
    for i in range(n + 1):
        s1 = a + i * h
        c = 1 if i in (0, n) else (4 if i % 2 else 2)
        if s1 <= 0:
            continue
        w, s2m, lsq = inner(s1)
        S[0] += c * w
        S[1] += c * w * s1
        S[2] += c * s2m
        S[3] += c * lsq
    return [x * h / 3 for x in S]

def report(name, m, md, MW):
    md2 = (md / m) ** 2
    w, wy, s2, lsq = moments(md2)
    m1 = wy / w
    eps = (m / MW) ** 2
    interf = -(m**2 * md**2 / MW**2) / m**2 * s2 / w        # in units m = 1: -(md2 eps) <s2>/<w>
    square = (m * md / MW**2) ** 2 * m**2 * lsq / (4 * w)     # (m md/M^2)^2 <(p.k)(pd.kbar)>/(4<w>/4)
    print(f"{name}: md^2/m^2 = {md2:.6e}, eps = {eps:.6e}")
    print(f"  m1 = {m1:.8f}  (massless 0.3), 2 eps m1 = {2*eps*m1:.6e}, (3/5) eps = {0.6*eps:.6e}")
    print(f"  longitudinal: interference {interf:.3e}, square {square:.3e}")

if __name__ == "__main__":
    # E8 inputs only (electron units -> GeV via the electron mass): muon and tau rows
    # (PMFermionConstants.RowTemplate.muon_value, tau_value) and the tree M_W
    # (PMConstants.ElectroweakBounds.w_squared_bounds: 78.96 < M_W < 78.97 GeV).
    me = 0.00051099895069
    mmu = 206.76827225 * me
    mtau = 3477.365 * me
    for MW in (78.96, 78.97):
        print(f"--- E8 M_W = {MW} GeV")
        report("muon", mmu, me, MW)
        report("tau -> mu", mtau, mmu, MW)
        report("tau -> e", mtau, me, MW)
    w, wy, _, _ = moments(0.0, 20000)
    print(f"check massless m1 = {wy/w:.8f}")
