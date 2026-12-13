#!/usr/bin/env python3
"""Cheap test (2026-12-10): a hadron spectral function R(s) from vector poles plus a perturbative
continuum, applied to the two downstream uses (HadronsSubstrate TODO §7):

  muon hadronic two-loop coefficient  H_had = (1/6) int ds/s R(s) Gamma1(sqrt s)   (units (alpha/pi)^2)
  hadronic Delta alpha(M_Z)           ~ (alpha/3 pi) int ds/s R(s)               (s << M_Z^2)

Gamma1 is the muon one-loop rate with a massive photon (tools/radiative_h2_gamma1.txt, from
radiative_h2_electron_loop.py; the electron-loop term is the same integral with the lepton density).
A narrow pole of mass M and leptonic width G_ee adds 9 pi G_ee/(alpha^2 M) delta(s - M^2) to R.

COMPARISON INPUTS (not PM values): the pole widths G_ee, the continuum R levels and alpha_s, and the
target band [-0.0440, -0.0416] (arXiv:2607.02657 eqs. 13-14; MuonDecay.hadronicTwoLoop_lo/hi).
PM supplies the pole masses (HadronsSubstrate SpinFlip: rho 759.3 MeV). PM does not supply the residues.
Result: data masses -0.0431 (inside the band); PM rho mass -0.0445 (just outside, rho part ~ M^-3).
Delta alpha_had(M_Z): 0.0282 (data 0.0277). So the residues (vector decay constants) are the missing
PM input; fpi and fK are themselves assigned counts (HadronsTransitions.EmissionScale), so a vector count
would be a fit until the emission space is derived.
"""
import os, numpy as np
from scipy.interpolate import CubicSpline
from scipy.integrate import quad

here = os.path.dirname(os.path.abspath(__file__))
d = np.loadtxt(os.path.join(here, 'radiative_h2_gamma1.txt'))
lam, G = d[:, 0], d[:, 1]; t = np.log(lam**2); cs = CubicSpline(t, G)
A = np.array([[t[-2]*np.exp(-t[-2]), np.exp(-t[-2])], [t[-1]*np.exp(-t[-1]), np.exp(-t[-1])]])
a, b = np.linalg.solve(A, G[-2:])
def gamma1(l):
    u = np.log(l*l)
    return float(cs(u)) if u <= t[-1] else (a*u + b)*np.exp(-u)

MMU, ALPHA, MZ = 105.6583755, 1/137.035999, 91187.6
def pole_h(M, gee_keV): return (1/6)*9*np.pi*(gee_keV*1e-3)/(ALPHA**2*M)*gamma1(M/MMU)
def cont_h(m0, m1, r):
    u1 = np.log((m1/MMU)**2) if m1 else 60.0
    return (1/6)*quad(lambda u: r*gamma1(np.exp(u/2)), np.log((m0/MMU)**2), u1, limit=200)[0]
def pole_da(M, gee_keV): return 3*(gee_keV*1e-3)/(ALPHA*M)
def cont_da(m0, m1, r): return ALPHA/(3*np.pi)*r*np.log(m1**2/m0**2)

R_uds, R_udsc, R_udscb = 2*(1+0.3/np.pi), (10/3)*(1+0.2/np.pi), (11/3)*(1+0.12/np.pi)
for label, mrho in (('data rho mass', 775.26), ('PM rho mass (SpinFlip)', 759.3)):
    momega = 782.66*mrho/775.26
    h = pole_h(mrho, 7.04) + pole_h(momega, 0.60) + pole_h(1019.46, 1.27) \
        + cont_h(1100, 3700, R_uds) + cont_h(3700, None, R_udsc)
    da = pole_da(mrho, 7.04) + pole_da(momega, 0.60) + pole_da(1019.46, 1.27) + pole_da(3096.9, 5.53) \
        + pole_da(3686.1, 2.33) + pole_da(9460.3, 1.34) + cont_da(1100, 3700, R_uds) \
        + cont_da(3700, 10500, R_udsc) + cont_da(10500, MZ, R_udscb)
    print(f'{label}: H_had = {h:.4f} (band -0.0440..-0.0416), Delta alpha_had(MZ) ~ {da:.4f} (0.0277)')
