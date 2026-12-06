"""Check (no data): the muon's one-loop radiative number from the fixed-q^2 factorization.

Muon decay at O(alpha): the photon touches only the mu-e line (the neutrino pair is neutral), so
the rate is the integral over the pair mass y = q^2/m^2 of mu -> e + (vector of mass^2 y), weighted
uniformly in y (Fermi contact: the propagator is constant). The tree weight is
F0(y) = 2(1-y)^2(1+2y), with int_0^1 F0 = 1 (the 192 pi^3 normalization). The one-loop function
for a V-A current to a massless daughter plus a vector of mass^2 y, abelian (C_F -> 1), is the
heavy-to-light function F1 (Jezabek-Kuhn; Theory of Top Quark Production and Decay,
hep-ph/9707321 eq. 1.66). Result: int_0^1 F1 dy = pi^2 - 25/4 to 30 digits, the Kinoshita-Sirlin
number, so Gamma = Gamma0 (1 - (alpha/2pi)(pi^2 - 25/4)).
"""
from mpmath import mp, polylog, log, pi, quad
mp.dps = 30
F0 = lambda y: 2*(1-y)**2*(1+2*y)
F1 = lambda y: (F0(y)*(pi**2 + 2*polylog(2, y) - 2*polylog(2, 1-y))
                + 4*y*(1-y-2*y**2)*log(y) + 2*(1-y)**2*(5+4*y)*log(1-y) - (1-y)*(5+9*y-6*y**2))
print('int F0 =', quad(F0, [0, 1]))
print('int F1 =', quad(F1, [0, 1]), ' pi^2 - 25/4 =', pi**2 - mp.mpf(25)/4)
