#!/usr/bin/env python3
"""Derive the three-flavour strong coupling at the tau mass from the E8 inputs.

No measured constant is used in src/.  This comparison tool takes only the E8
strong coupling at the Z, the E8 tree Z mass, and the E8 colour rows.  The
quark thresholds are solved self-consistently from the rows read at one common
scale mu*, because colour rows are MS-bar masses m_q(mu*) at that scale
(PMFermionConstants.ReadoutScale).

Running: four-loop MS-bar beta function (van Ritbergen-Vermaseren-Larin,
hep-ph/9701390), three-loop quark-mass anomalous dimension (Chetyrkin,
hep-ph/9703278), and two-/three-loop MS-bar decoupling at mu = m_q(m_q)
(Chetyrkin-Kniehl-Steinhauser, hep-ph/9706430, eqs. (msb) and (cms)).

The E8 row values are computed from the RowTemplate formula (D=4, Delta=43,
sigma=5, chi=2, causal alpha), not read from measured quark masses.  The
electron mass only converts the rows and the E8 tree Z mass to GeV.

Self-test (tools only): with PDG m_c(m_c)=1.273, m_b(m_b)=4.183,
M_Z=91.1876 and alpha_s(M_Z)=0.1180, the same code gives alpha_s^(3)(m_tau)
about 0.312.
"""
import math
import mpmath as mp

mp.mp.dps = 50
Z3 = mp.zeta(3)
Z2 = mp.zeta(2)

# E8 inputs
D, DELTA, SIGMA, CHI = 4, 43, 5, 2
ALPHA0 = mp.mpf('0.0072973525625')       # PMSubstrate.causalCoupling, midpoint of its bound
STRONG_LO = mp.mpf('0.11799520370')      # PMConstants.CurrentConstants.strong_bounds
STRONG_HI = mp.mpf('0.11799520373')
MZ_TREE_LO = mp.mpf('89.57')
MZ_TREE_HI = mp.mpf('89.58')
ME_GEV = mp.mpf('0.00051099895069')      # unit conversion only (PMSubstrate.SIUnits)


def toll(legs, a):
    return mp.mpf(legs) * a / (1 - a)


def margin(provision):
    return 1 / (7998 * provision)


def tau_row():
    return (CHI * DELTA**2 - SIGMA * DELTA - CHI - D +
            toll(SIGMA + CHI, ALPHA0) + toll(DELTA, ALPHA0) +
            margin(1 + SIGMA * DELTA + CHI * DELTA**2))


def charm_row():
    return (DELTA**2 + D * DELTA - 1 - 3 + toll(D, ALPHA0) + toll(DELTA, ALPHA0) +
            margin(DELTA**2 + D * DELTA))


def bottom_row():
    return (SIGMA * DELTA**2 - 1 - D + toll(D, ALPHA0) + toll(DELTA, ALPHA0) +
            margin(SIGMA * DELTA**2))


def strange_row():
    return (D * DELTA - 1 + toll(D, ALPHA0) + margin(D * DELTA))


TAU_GEV = tau_row() * ME_GEV
CHARM_GEV = charm_row() * ME_GEV
BOTTOM_GEV = bottom_row() * ME_GEV
STRANGE_GEV = strange_row() * ME_GEV


def beta(a, nf):
    """d a / d ln mu = -2 * (b0 a^2 + b1 a^3 + b2 a^4 + b3 a^5), a=alpha_s/pi."""
    b0 = (33 - 2 * nf) / 12
    b1 = (153 - 19 * nf) / 24
    b2 = (mp.mpf(2857) / 2 - mp.mpf(5033) * nf / 18 + mp.mpf(325) * nf * nf / 54) / 64
    b3 = (mp.mpf(149753) / 6 + 3564 * Z3 -
          (mp.mpf(1078361) / 162 + 6508 * Z3 / 27) * nf +
          (mp.mpf(50065) / 162 + 6472 * Z3 / 81) * nf * nf + mp.mpf(1093) * nf**3 / 729) / 256
    return b0 * a**2 + b1 * a**3 + b2 * a**4 + b3 * a**5


def gamma_m(a, nf):
    """d ln m / d ln mu = -2 * gamma_m(a), a=alpha_s/pi."""
    g0 = 1
    g1 = (mp.mpf(202) / 3 - mp.mpf(20) * nf / 9) / 16
    g2 = (1249 - (mp.mpf(2216) / 27 + mp.mpf(160) / 3 * Z3) * nf -
          mp.mpf(140) * nf * nf / 81) / 64
    return g0 * a + g1 * a**2 + g2 * a**3


def decouple_down(a, nf):
    """a_(nf-1) / a_nf at mu=m_h, CKS hep-ph/9706430 eqs. (msb), (cms)."""
    nl = nf - 1
    c2 = mp.mpf(11) / 72
    c3 = (-mp.mpf(82043) / 27648 * Z3 + mp.mpf(564731) / 124416 -
          mp.mpf(2633) / 31104 * nl)
    return a * (1 + c2 * a**2 + c3 * a**3)


def couple_up(a_low, nf_low):
    """Invert decouple_down for running upward through a threshold."""
    nf = nf_low + 1
    f = lambda x: decouple_down(x, nf) - a_low
    return mp.findroot(f, a_low)


def dalpha_dx(a, nf):
    return 2 * beta(a, nf)


def dlnm_dx(a, nf):
    return 2 * gamma_m(a, nf)


def rk4_step(f, x, y, h):
    """Scalar RK4 step (y is an mpf)."""
    k1 = f(x, y)
    k2 = f(x + h / 2, y + h * k1 / 2)
    k3 = f(x + h / 2, y + h * k2 / 2)
    k4 = f(x + h, y + h * k3)
    return y + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6


def rk4_step_vec(f, x, y, h):
    """RK4 step for a two-component list y=[alpha, ln m]."""
    k1 = f(x, y)
    y2 = [y[i] + h * k1[i] / 2 for i in range(2)]
    k2 = f(x + h / 2, y2)
    y3 = [y[i] + h * k2[i] / 2 for i in range(2)]
    k3 = f(x + h / 2, y3)
    y4 = [y[i] + h * k3[i] for i in range(2)]
    k4 = f(x + h, y4)
    return [y[i] + h * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) / 6 for i in range(2)]


def integrate_alpha(nf, x0, a0, x1, h=mp.mpf('0.001')):
    n = int(mp.ceil(abs(x1 - x0) / h))
    if n == 0:
        return a0
    step = (x1 - x0) / n
    x, a = x0, a0
    for _ in range(n):
        a = rk4_step(lambda xx, aa: dalpha_dx(aa, nf), x, a, step)
        x += step
    return a


def alpha_at_x(x_target, alpha_mz, mz, thresholds, h=mp.mpf('0.001')):
    """Run down x=ln(MZ/mu); thresholds are [(mass_GeV, nf_before), ...]."""
    x = mp.mpf(0)
    a = alpha_mz / mp.pi
    nf = 5
    th = sorted([(mp.log(mz / m), nf0) for (m, nf0) in thresholds])
    for xh, nf0 in th:
        if x_target <= xh:
            break
        a = integrate_alpha(nf, x, a, xh, h)
        a = decouple_down(a, nf)
        nf = nf0 - 1
        x = xh
    return integrate_alpha(nf, x, a, x_target, h), nf


def mass_at_mu(start_mass, mu_start, target_mass, alpha_mz, mz, thresholds, h=mp.mpf('0.001')):
    """Integrate m from m(mu_start)=start_mass to mu=target_mass, through thresholds."""
    x0 = mp.log(mz / mu_start)
    x1 = mp.log(mz / target_mass)
    th = sorted([(mp.log(mz / m), nf0) for (m, nf0) in thresholds])
    a0, nf0 = alpha_at_x(x0, alpha_mz, mz, thresholds, h)
    x, a, nf, lm = x0, a0, nf0, mp.log(start_mass)
    sign = 1 if x1 >= x0 else -1
    while (x1 - x) * sign > 1e-30:
        # next threshold in the direction of travel
        nxt = None
        for xh, nf_th in th:
            if sign > 0 and xh > x + 1e-30 and xh <= x1 + 1e-30:
                if nxt is None or xh < nxt[0]:
                    nxt = (xh, nf_th)
            if sign < 0 and xh < x - 1e-30 and xh >= x1 - 1e-30:
                if nxt is None or xh > nxt[0]:
                    nxt = (xh, nf_th)
        stop = x1 if nxt is None else nxt[0]
        n = max(1, int(mp.ceil(abs(stop - x) / h)))
        step = (stop - x) / n
        for _ in range(n):
            # RK4 on (alpha, ln m) with fixed nf
            def f(xx, yy):
                aa, ll = yy
                return [dalpha_dx(aa, nf), dlnm_dx(aa, nf)]
            y = rk4_step_vec(f, x, [a, lm], step)
            a, lm = y[0], y[1]
            x += step
        if nxt is not None:
            if sign > 0:
                a = decouple_down(a, nf)
                nf -= 1
            else:
                a = couple_up(a, nf)
                nf += 1
            x = nxt[0]
    return mp.exp(lm)


def solve_thresholds(mu_star, alpha_mz, mz, h=mp.mpf('0.005'), iters=8):
    """Solve m_q(m_q) from row_q = m_q(mu*), self-consistently."""
    mb = BOTTOM_GEV
    mc = CHARM_GEV
    for _ in range(iters):
        th = [(mb, 5), (mc, 4)]
        mb_new = mass_at_mu(BOTTOM_GEV, mu_star, mb, alpha_mz, mz, th, h)
        mc_new = mass_at_mu(CHARM_GEV, mu_star, mc, alpha_mz, mz, th, h)
        if abs(mb_new - mb) < mp.mpf('1e-12') and abs(mc_new - mc) < mp.mpf('1e-12'):
            mb, mc = mb_new, mc_new
            break
        mb, mc = mb_new, mc_new
    return mb, mc


def alphas_mtau(alpha_mz, mz, mb, mc, h=mp.mpf('0.001')):
    """alpha_s^(nf=3) at m_tau.  Cross b and c thresholds, then run the
    three-flavour coupling to m_tau (belt: m_c may lie below m_tau, so the last
    leg can run upward; this is the standard nf=3 scheme at the tau scale)."""
    x_tau = mp.log(mz / TAU_GEV)
    x, a, nf = mp.mpf(0), alpha_mz / mp.pi, 5
    for mass, nf_new in [(mb, 4), (mc, 3)]:
        xh = mp.log(mz / mass)
        if xh <= x:
            continue
        a = integrate_alpha(nf, x, a, xh, h)
        a = decouple_down(a, nf)
        nf, x = nf_new, xh
    a = integrate_alpha(nf, x, a, x_tau, h)
    return a * mp.pi


def scan(h=mp.mpf('0.005'), n_mu=7, n_mz=3):
    mu_lo, mu_hi = TAU_GEV, BOTTOM_GEV
    mz_lo, mz_hi = MZ_TREE_LO, MZ_TREE_HI / mp.sqrt(1 - mp.mpf('0.04'))
    vals = []
    for i in range(n_mu):
        mu = mu_lo + (mu_hi - mu_lo) * i / (n_mu - 1)
        for j in range(n_mz):
            mz = mz_lo + (mz_hi - mz_lo) * j / (n_mz - 1)
            for alpha_z in (STRONG_LO, STRONG_HI):
                mb, mc = solve_thresholds(mu, alpha_z, mz, h)
                ms_tau = mass_at_mu(STRANGE_GEV, mu, TAU_GEV, alpha_z, mz,
                                    [(mb, 5), (mc, 4)], h)
                vals.append((alphas_mtau(alpha_z, mz, mb, mc, h), mu, mz, mb, mc, ms_tau))
    lo = min(vals, key=lambda v: v[0])
    hi = max(vals, key=lambda v: v[0])
    return lo, hi, vals


def self_test():
    mz = mp.mpf('91.1876')
    alphas = mp.mpf('0.1180')
    mb = mp.mpf('4.183')
    mc = mp.mpf('1.273')
    val = alphas_mtau(alphas, mz, mb, mc, mp.mpf('0.001'))
    print(f'self-test alpha_s^(3)(m_tau) = {mp.nstr(val, 6)}  (target about 0.312 +/- 0.002)')


if __name__ == '__main__':
    print(f'E8 rows (electron units): tau={tau_row()}, charm={charm_row()}, '
          f'bottom={bottom_row()}, strange={strange_row()}')
    print(f'E8 rows (GeV, unit conversion only): tau={TAU_GEV}, charm={CHARM_GEV}, '
          f'bottom={BOTTOM_GEV}, strange={STRANGE_GEV}')
    self_test()
    lo, hi, vals = scan()
    print('scan minimum:', mp.nstr(lo[0], 8), 'at mu*=', mp.nstr(lo[1], 8), 'MZ=', mp.nstr(lo[2], 8),
          'mb(mb)=', mp.nstr(lo[3], 8), 'mc(mc)=', mp.nstr(lo[4], 8))
    print('scan maximum:', mp.nstr(hi[0], 8), 'at mu*=', mp.nstr(hi[1], 8), 'MZ=', mp.nstr(hi[2], 8),
          'mb(mb)=', mp.nstr(hi[3], 8), 'mc(mc)=', mp.nstr(hi[4], 8))
    print('enclosing interval (rounded outward):',
          mp.nstr(mp.floor(lo[0] * 1000) / 1000, 6), 'to',
          mp.nstr(mp.ceil(hi[0] * 1000) / 1000, 6))
    ms_lo = min(vals, key=lambda v: v[5])
    ms_hi = max(vals, key=lambda v: v[5])
    print('m_s(m_tau) minimum:', mp.nstr(ms_lo[5], 8), 'at mu*=', mp.nstr(ms_lo[1], 8),
          'MZ=', mp.nstr(ms_lo[2], 8))
    print('m_s(m_tau) maximum:', mp.nstr(ms_hi[5], 8), 'at mu*=', mp.nstr(ms_hi[1], 8),
          'MZ=', mp.nstr(ms_hi[2], 8))
    print('m_s(m_tau) enclosing interval (rounded outward, GeV):',
          mp.nstr(mp.floor(ms_lo[5] * 1000) / 1000, 6), 'to',
          mp.nstr(mp.ceil(ms_hi[5] * 1000) / 1000, 6))
