"""Check (no data): the electron-loop part of the two-loop muon-decay number from the one-loop integrand.

Dispersive method: an electron loop in the photon line is a photon of mass^2 s weighted by the loop's
spectral density, (alpha/3 pi) rho(s) ds/s, rho = (1 + 2 m_e^2/s) sqrt(1 - 4 m_e^2/s). The cut of the
massive photon is the real e+e- pair. So the O(alpha^2) electron-loop term of the rate is
  (alpha/pi)^2 He,   He = (1/6) int_{4 m_e^2}^inf ds/s rho(s) Gamma1(sqrt s),
with Gamma1(lambda) the one-loop correction (vertex + self-energies + real photon, all with photon
mass lambda; units alpha/2pi; y-integrated with weight F0) from radiative_f1_from_integrands.py.
In terms of alpha_r/pi with 1/alpha_r = 1/alpha - (2/3pi) ln(m_mu/m_e):
  H2e = He - H1 (2/3) ln(m_mu/m_e),  H1 = 25/8 - pi^2/2.
Run 2026-12-06 (26 lambda points from 2 m_e to 35 m_mu, about 25 min on 2 cores):
  m_e = m_mu/206.768: H2e = 3.1617; m_e -> 0 (quadratic fit over m_e x 1..3): H2e = 3.22016.
  van Ritbergen-Stuart (hep-ph/9812323, alpha_r = alpha_MSbar(m_mu) = 1/135.90): 3.22034.
  With a +1/(6 pi) in 1/alpha_r the same numbers give 3.5218: that scheme does not go with 6.743.
Usage: python3 radiative_h2_electron_loop.py LAMBDA   (prints Gamma1(LAMBDA));
       python3 radiative_h2_electron_loop.py fit FILE (FILE: lines "lambda Gamma1").
"""
import sys, os, numpy as np
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, 'radiative_f1_from_integrands.py')).read().split("if __name__")[0]
exec(src)

def R(Y, lam):
    v = virtual(Y, lam)
    if lam < 1 - Y**0.5 - 1e-9:
        n = 16 if lam > 0.03 else 30
        v += real(Y, lam, nw=n, nc=n)
    return v

def Gamma1(lam, ny=12):
    xg, wg = np.polynomial.legendre.leggauss(ny)
    edges = [0, 1] if lam >= 1 else [0, (1-lam)**2, 1]
    tot = 0
    for a, b in zip(edges[:-1], edges[1:]):
        ys = (b-a)/2*xg+(a+b)/2; ws = (b-a)/2*wg
        for y, w in zip(ys, ws):
            tot += w*2*(1-y)**2*(1+2*y)*R(y, lam)
    return tot

def fit(path):
    from scipy.interpolate import CubicSpline
    from scipy.integrate import quad
    d = np.array(sorted(tuple(map(float, l.split())) for l in open(path) if l.strip()))
    lam, G = d[:, 0], d[:, 1]; t = np.log(lam**2); cs = CubicSpline(t, G)
    A = np.array([[t[-2]*np.exp(-t[-2]), np.exp(-t[-2])], [t[-1]*np.exp(-t[-1]), np.exp(-t[-1])]])
    a, b = np.linalg.solve(A, G[-2:]); tail = quad(lambda u: (a*u+b)*np.exp(-u), t[-1], np.inf)[0]
    H1 = 25/8-np.pi**2/2; out = []
    for f in [1, 1.25, 1.5, 2, 3]:
        me = f/206.7682722
        rho = lambda s: (1+2*me**2/s)*np.sqrt(max(0, 1-4*me**2/s))
        I = quad(lambda u: rho(np.exp(u))*cs(u), np.log(4*me**2), t[-1], limit=400, points=[0.0])[0]
        out.append((me, (I+tail)/6 - H1*2*np.log(1/me)/3))
    m = np.array(out); p = np.polyfit(m[:, 0], m[:, 1], 2)
    for me, h in out: print(f'm_e/m_mu = {me:.5f}  H2e = {h:.5f}')
    print(f'm_e -> 0: H2e = {p[-1]:.5f}   (van Ritbergen-Stuart 3.22034)')

if __name__ == '__main__':
    if sys.argv[1] == 'fit': fit(sys.argv[2])
    else: print(sys.argv[1], Gamma1(float(sys.argv[1])))
