"""How far the whole number of a link spreads in light at rest, for small phases.

Rule: E8Action.WholeRate with the price g = 1/3 for the squares and q n^2/2 for a number.
A wave turns by w in each tick, sin(w/2) = sqrt(g) k/2, with k^2 = 4 sum sin^2(k_j/2).
At rest the mean of n^2 on a link is (2/3) f(w)/(2q), and f lies between sin(w) and 2 tan(w/2):
the two are the number just before or after a whole kick, and in the middle of one.
q is 4 pi alpha / sqrt 3, with alpha from the E8 impedance formula. No measured number is used.
"""
import numpy as np
from flux_walk import UNIT

L = 60
k = 2 * np.pi * (np.arange(L) + 0.5) / L
s = np.sin(k / 2) ** 2
square = 4 * (s[:, None, None] + s[None, :, None] + s[None, None, :])
w = 2 * np.arcsin(np.sqrt(square / 3) / 2)
for name, f in (("least", np.sin(w)), ("most", 2 * np.tan(w / 2))):
    print(name, "spread of n:", round(float(np.sqrt(f.mean() / (3 * UNIT))), 2))
