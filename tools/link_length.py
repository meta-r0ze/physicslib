"""How long is a link, if each slot of a refresh reads it once in a step (src/E8Transitions/Readers.lean, `per_slot`, and what is against it)? By number.

Then 1/alpha on the links is 43 pi, and far away it is Z. The vacuum of matter has to make up for the difference, 1.9475.
How much it does depends on the mass of a record in prices of a hop, m = 4 sqrt 2 M / (43 rho), with M in electron masses and
rho the links that light goes over in a tick (E8Transitions.Pace). The sum over a kind of matter is that of tools/link_screening.py.
Leptons have their rows. A light quark is taken as a third of a nucleon, and this is crude. No measured number goes in.

    python3 tools/link_length.py
"""
import math, pathlib, sys
from scipy.optimize import brentq
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from link_screening import shift
Z = 137.0359992123814
NEED = Z - 43 * math.pi
KINDS = [("e", 1, 1), ("mu", 206.768, 1), ("u", 612.4, 4 / 3), ("d", 612.4, 1 / 3), ("s", 955, 1 / 3), ("tau", 3477, 1), ("c", 3030, 4 / 3)]


def total(rho, kinds):
    return sum(q * shift(4 * 2**.5 * m / (43 * rho)) for _, m, q in kinds)


print("asked for: %.4f" % NEED)
for name, rho in (("carrier cube, 1.354 places", 14.44), ("carrier cube, 0.701 fm", 12.81)):
    print("%s: %.3f with leptons e and mu, %.3f with all" % (name, total(rho, KINDS[:2]), total(rho, KINDS)))
print("one clock for the links and the electron, k slots in a step of light:", ", ".join("k %d: %.3f" % (k, total(1 / k, KINDS)) for k in (1, 4, 43)))
for name, kinds in (("e alone", KINDS[:1]), ("leptons", [KINDS[0], KINDS[1], KINDS[5]]), ("all", KINDS)):
    rho = math.exp(brentq(lambda x: total(math.exp(x), kinds) - NEED, 0, 9))
    print("%s: %.1f links in a tick, a link of %.3f fm" % (name, rho, 386.159 / 43 / rho))
