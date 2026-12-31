#!/usr/bin/env python3
"""How much hold do the filled waves have, and how much is asked for? (src/E8Action/TODO.md). By number.

What lines give: the filled waves of tools/nucleon_wide.py, for a line with the price 1 for a unit of length, with and without the weight of a line
(src/E8Action/Link/LineWeight.lean). The hold for a volume is 3/pi^2 * sum over the momenta p^2 s(p), for three colours and one kind of quark.
What is asked for: a pion is a small turn of the hold, so (m_u + m_d) times the hold for a volume is f^2 m^2, with f the decay constant over the
root of two and m the mass of a pion. These four are rows of E8 (HadronTransitions.PionWidth, HadronConstants.CompositeMasses, ParticleConstants.LightPair).
The weight is put in to first order in the speeds, and tools/vacuum_speed.py shows that the filled state is then not the least one. A line that acts at once
also breaks the speed limit for a pion. So the first lines are a record of what fails.
The price of a line in MeV is not a row, so the last lines take it from 400 to 460 MeV for its root. This is by hand.

    python3 tools/vacuum_hold.py
"""
import numpy as np
from scipy.interpolate import CubicSpline
import nucleon_wide as wide
p, f, _, knots = wide.vacuum(160, 0., 0., 10., "none"); q = np.linspace(1e-3, 8, 8000)
s = np.sin(CubicSpline(knots, np.concatenate([[np.pi / 2], f, [0]]))(q / (q + wide.L))); plain = 3 / np.pi**2 * np.trapezoid(q * q * s, q); weight = plain * (4 / 3)**1.5
print(f"lines give {plain:.4f}, and with their weight {weight:.4f}, in units of the price of a line to the power 3/2")
me = .51099895; ask = (130.275**2 / 2) * 136.8**2 / ((4 + 8.5663) * me)
print(f"asked for: the cube of {ask**(1/3):.0f} MeV")
for g in (400, 440, 460): print(f"root of the price {g} MeV: {ask/g**3:.3f}, {ask/g**3/weight:.0f} times what lines give")

# The join of a quark in a nucleon, if the filled waves have the hold and the stiffness that the pion asks for (src/HadronAction/FilledWaves.lean).
# The hold of a wave is W0 / (1 + (p/L)^2)^n. W0 and L are fixed by the size of the hold and by f, with the usual sum for f. Nothing of a nucleon goes in.
from scipy.optimize import fsolve
q = np.linspace(2e-3, 60, 60000); f = 130.275 / 2**.5
for g in (420, 460):
    for n in (2., 3.):
        def rows(x):
            W = np.exp(x[0]) / (1 + (q / np.exp(x[1]))**2)**n; E = np.sqrt(q * q + W * W)
            return [np.log(3 / np.pi**2 * np.trapezoid(q * q * W / E, q) / (ask / g**3)),
                    np.log(3 / (2 * np.pi**2) * np.trapezoid(q * q * (W * W - q * W * np.gradient(W, q) / 4) / E**3, q) / (f / g)**2)]
        W0, L = np.exp(fsolve(rows, [np.log(1.2), np.log(1.4)])); p = np.linspace(.002, 14, 3000); w = W0 / (1 + (p / L)**2)**n
        wave = p, np.arctan2(w, p), np.sqrt(p * p + w * w), np.concatenate([[0], p / (p + wide.L), [1]])
        N, D = (wide.quark(*wave, 0, s, top=8, C=1 / 6) for s in (-3, 3))
        print(f"price {g}, form {n:.0f}, W0 {W0*g:.0f} MeV: J {N[1]:.2f}, middle taken out {N[2]:.2f}, g_A with no pairs {5/9*(1+2*N[2]):.2f}, gap to the Delta {3*(D[0]-N[0])*g:.0f} MeV", flush=True)
