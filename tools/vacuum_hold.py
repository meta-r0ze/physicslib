#!/usr/bin/env python3
"""How much hold do the filled waves have, and how much is asked for? (src/E8Action/TODO.md). By number.

What lines give: the filled waves of tools/nucleon_wide.py, for a line with the price 1 for a unit of length, with and without the weight of a line
(src/E8Action/Link/LineWeight.lean). The hold for a volume is 3/pi^2 * sum over the momenta p^2 s(p), for three colours and one kind of quark.
What is asked for: a pion is a small turn of the hold, so (m_u + m_d) times the hold for a volume is f^2 m^2, with f the decay constant over the
root of two and m the mass of a pion. These four are rows of E8 (HadronTransitions.PionWidth, HadronConstants.CompositeMasses, ParticleConstants.LightPair).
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
