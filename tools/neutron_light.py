"""The outer correction of the neutron, term by term, and the light of the electron in it (NeutronLight).

The certificate (tools/neutron_rc_certificate.py) has the whole function g as an input. Here it is split. The term
`light` comes from the pulse (NeutronLight.outer_term), up to the constant ln(2 Lambda), with Lambda the bill of the
shortest wave that is counted. The other terms are not derived. Comparison only, no certified value.
"""
import numpy as np

ALPHA, E0, PROTON = 1 / 137.0359992, 2.5309886, 1836.1527  # the impedance value of the repo, and two rows


def dilog(x):
    """Li2 for 0 <= x < 1, from its integral."""
    t = (np.arange(4000) + 0.5) / 4000
    return -np.mean(np.log1p(-np.outer(x, t)) / t, axis=1)


n = 4000
s = (np.arange(n) + 0.5) / n
w = 1 + (E0 - 1) * s**2 * (3 - 2 * s)  # points close together at both ends
dw = (E0 - 1) * 6 * s * (1 - s) / n
p = np.sqrt(w**2 - 1)
b, d = p / w, E0 - w
a = np.arctanh(b) / b
x = 2 * np.pi * ALPHA * w / p
base = x / (1 - np.exp(-x)) * p * w * d**2 * dw


def light(top):
    """All waves up to the bill `top`, to first order, relative to d^2."""
    return 4 * (a - 1) * (np.log(d / top) - 1.5)


if __name__ == "__main__":
    size = base.sum()
    part = lambda g: 100 * ALPHA / (2 * np.pi) * (base * g).sum() / size
    terms = {
        "very short waves, 3 ln(m_p/m_e) - 3/4": np.full(n, 3 * np.log(PROTON) - 0.75),
        "light, 4(artanh b/b - 1)(ln 2D - 3/2)": 4 * (a - 1) * (np.log(2 * d) - 1.5),
        "recoil of the electron": 4 * (a - 1) * d / (3 * w) + a * d**2 / (6 * w**2),
        "the electron's own wave": -4 / b * dilog(2 * b / (1 + b)) + a * (2 * (1 + b**2) - 4 * a * b),
    }
    print(f"phase integral with the pull {size:.5f}")
    for name, g in terms.items():
        print(f"  {name:42s} {part(g):+.3f} %")
    print(f"  {'all':42s} {part(sum(terms.values())):+.3f} %")
    print("light alone, for waves up to the bill Lambda (in electron masses):")
    for top in (E0 - 1, E0, 10):
        print(f"  Lambda = {top:6.3f}: {part(light(top)):+.3f} %")
