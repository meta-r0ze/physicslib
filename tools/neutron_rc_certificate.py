#!/usr/bin/env python3
"""Interval-arithmetic enclosure of the E8 neutron lifetime with the full Fermi factor and the
electron's outer radiative correction (continuum route; HadronsSubstrate REVIEW §0, §2).

Inputs are the E8 bounds already proved in Lean: alpha (E8Constants.Values.alpha_bounds),
E0 = m_n - m_p (NeutronContinuum.cutoff_bounds), m_p (CompositeMasses.proton_value), G_F and
hbar/m_e (Values.fermiME_tight, electronTime_tight). The rate is
  G_F^2 |V_ud|^2 R (1 + 3 g_A^2) f / (2 pi^3),  |V_ud|^2 R = 32/33,  g_A = 5/4,
  f = int_1^E0 F(E) p E (E0-E)^2 [1 + (alpha/2pi) g(E, E0)] dE,
F = 2 pi eta/(1 - e^{-2 pi eta}) (eta = alpha E/p), g = Sirlin's function.
On the interior, interval arithmetic encloses every dyadic cell. The Li2 series
has a geometric remainder bound; the tail is bounded by integrating an explicit
logarithmic majorant. The head uses a uniform bound on the cancelled kernel.

Usage: python3 tools/neutron_rc_certificate.py  (requires mpmath)
"""
from mpmath import iv


def li2_small(u):
    """Bound the positive series for 0 <= u <= 1/2."""
    assert u.a >= 0 and u.b <= iv.mpf(1) / 2
    terms = 24
    partial = iv.mpf(0)
    for k in range(terms, 0, -1):
        partial = u * (partial + iv.mpf(1) / k**2)
    remainder = u ** (terms + 1) / ((terms + 1) ** 2 * (1 - u))
    return partial + iv.mpf([0, remainder.b])


def li2(u):
    """Reflect to [0, 1/2] using Euler's dilogarithm identity."""
    half = iv.mpf(1) / 2
    if u.b <= half:
        return li2_small(u)
    if u.a >= half:
        return iv.pi**2 / 6 - iv.log(u) * iv.log(1 - u) - li2_small(1 - u)
    lo = li2_small(iv.mpf([u.a, half]))
    hi = li2(iv.mpf([half, u.b]))
    return iv.mpf([min(lo.a, hi.a), max(lo.b, hi.b)])


def kernels(energy, alpha, endpoint, proton):
    momentum = iv.sqrt(energy**2 - 1)
    beta = momentum / energy
    delta = endpoint - energy
    x = 2 * iv.pi * alpha * energy / momentum
    fermi = 2 * iv.pi * alpha * energy**2 * delta**2 / (1 - iv.exp(-x))
    atanh = iv.log((1 + beta) / (1 - beta)) / 2
    g = (
        3 * iv.log(proton) - iv.mpf(3) / 4
        + 4 * (atanh / beta - 1) * (delta / (3 * energy) - iv.mpf(3) / 2 + iv.log(2 * delta))
        - 4 / beta * li2(2 * beta / (1 + beta))
        + atanh / beta * (2 * (1 + beta**2) + delta**2 / (6 * energy**2) - 4 * atanh)
    )
    return fermi, fermi * (1 + alpha / (2 * iv.pi) * g)


def endpoint_allowances(alpha, endpoint, proton, head_width, tail_start):
    """Enclose both endpoint pieces, uniformly in the input intervals."""
    assert 0 < alpha.a and alpha.b < iv.mpf("0.008")
    assert 1 < proton.a and iv.log(proton).b < 8
    assert endpoint.a > iv.mpf("2.5") and endpoint.b < 3
    assert iv.pi.b < iv.mpf("3.2")

    # At the head, delta is between 1 and 2, beta < 1/100, and x > 1.
    # atanh(beta)/beta <= 1/(1-beta^2) < 2, and Li2(u) <= u/(1-u)
    # gives Li2(2*beta/(1+beta))/beta <= 2/(1-beta) < 3.
    # Bounding each term in g gives |g| <= 24 + 1 + 4*(2/3+3/2+2)
    # + 12 + 2*(4+4/6+4/50) < 100. The radiative multiplier is in [0, 2].
    head_end = 1 + head_width
    assert head_end < iv.mpf("1.01")
    assert endpoint.a - head_end > 1
    assert iv.sqrt(head_end**2 - 1) < iv.mpf("0.01")
    assert 2 * iv.pi * alpha.a > iv.sqrt(head_end**2 - 1) and iv.exp(-1) < iv.mpf("0.5")
    assert alpha.b * 100 / (2 * iv.pi) < 1
    # Fermi kernel <= 4*pi*alpha*head_end^2*2^2. Include the multiplier.
    assert 2 * 4 * iv.pi * alpha.b * head_end**2 * 4 < 1

    # At the tail, 1/2 < beta < 0.95, atanh(beta) < 2, and Li2(u) <= 2
    # by the positive series and 1/n^2 <= 1/(n*(n-1)) for n >= 2.
    # Thus |g| <= 100 + 20*|log(2*delta)|, and the multiplier is bounded
    # in absolute value by 2 + |log(2*delta)|.
    tail_width = (endpoint.b - tail_start).b
    assert 2 < tail_start < endpoint.a and 0 < tail_width < iv.mpf(1) / 2
    assert iv.sqrt(1 - 1 / endpoint.b**2) < iv.mpf("0.95")
    assert iv.log(39) / 2 < 2
    assert alpha.b * 20 / (2 * iv.pi) < 1
    # The Fermi factor obeys x/(1-exp(-x)) <= 1+x by exp(x) >= 1+x.
    # The cancelled kernel is at most (E^2 + 2*pi*alpha*E^2)*delta^2 < 10*delta^2.
    assert 9 * (1 + 2 * iv.pi * alpha.b) < 10
    tail = 10 * tail_width**3 * (iv.mpf(7) / 9 - iv.log(2 * tail_width) / 3)
    return iv.mpf([0, head_width.b]) + iv.mpf([-tail.b, tail.b])


def enclose(alpha, endpoint, proton, cells=65536):
    # Dyadic endpoints and step make the entire partition exact.
    assert cells > 0 and cells & (cells - 1) == 0
    scale = 2**20
    lo = scale + 1
    hi = (2530988555 * scale) // 10**9 - 1
    start = iv.mpf(lo) / scale
    stop = iv.mpf(hi) / scale
    width = (stop - start) / cells
    allowance = endpoint_allowances(alpha, endpoint, proton, start - 1, stop)
    total_f = total_r = allowance
    for k in range(cells):
        cell = iv.mpf([start + k * width, start + (k + 1) * width])
        fermi, radiative = kernels(cell, alpha, endpoint, proton)
        total_f += width * fermi
        total_r += width * radiative
    return total_f, total_r


def main():
    iv.dps = 40
    alpha = iv.mpf(["0.007297352562", "0.007297352563"])
    endpoint = iv.mpf(["2.530988555", "2.530988656"])
    proton = iv.mpf(["1836.152673444", "1836.152673445"])
    electron_time = iv.mpf(["1.28808866e-21", "1.28808867e-21"])
    fermi_coupling = iv.mpf(["3.0456453e-12", "3.0456507e-12"])
    fermi, radiative = enclose(alpha, endpoint, proton)
    for label, integral, lower, upper in (
        ("Full Fermi factor", fermi, "922.9", "923.1"),
        ("Fermi with electron outer radiative correction", radiative, "909.2", "909.4"),
    ):
        lifetime = electron_time * 33 * iv.pi**3 / (91 * fermi_coupling**2 * integral)
        assert iv.mpf(lower) < lifetime < iv.mpf(upper)
        print(label, "integral:", integral)
        print(label, "lifetime in seconds:", lifetime)


if __name__ == "__main__":
    main()
