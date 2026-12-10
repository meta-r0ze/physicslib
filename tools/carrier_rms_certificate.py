#!/usr/bin/env python3
"""Certify the 3^3 confined carrier's lowest positive level and spin-up rms radius.

Construct 2H in Z[i] and count roots of its full characteristic polynomial.
Use the exact centre-seed Krylov spaces and outward-rounded intervals to
enclose the projected spin and rms radius at the isolated doublet.

Usage: python3 tools/carrier_rms_certificate.py  (requires sympy and mpmath)
"""
from itertools import product

import sympy as sp
from mpmath import iv
from sympy.polys.domains import QQ_I, ZZ_I
from sympy.polys.matrices import DomainMatrix


def cube_operator():
    """Return the doubled plain-truncation operator and the site order."""
    sites = list(product(range(3), repeat=3))
    site_index = {site: i for i, site in enumerate(sites)}
    beta = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]])
    gamma = sp.diag(1, 1, -1, -1)
    alpha = [
        sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]),
        sp.Matrix([[0, -sp.I, 0, 0], [sp.I, 0, 0, 0], [0, 0, 0, sp.I], [0, 0, -sp.I, 0]]),
        sp.diag(1, -1, -1, 1),
    ]
    onsite = (6 * beta).row_join(-beta * (sp.eye(4) + gamma)).col_join(
        (-beta * (sp.eye(4) - gamma)).row_join(6 * beta)
    )
    hops = [sp.diag(beta + sp.I * a, beta + sp.I * a) for a in alpha]
    rows = {}

    def insert_block(i, j, block):
        for x, y in product(range(8), repeat=2):
            if block[x, y]:
                rows.setdefault(8 * i + x, {})[8 * j + y] = ZZ_I.from_sympy(block[x, y])

    for i, site in enumerate(sites):
        insert_block(i, i, onsite)
        for axis, hop in enumerate(hops):
            if site[axis] < 2:
                neighbor = list(site)
                neighbor[axis] += 1
                j = site_index[tuple(neighbor)]
                insert_block(j, i, -hop)
                insert_block(i, j, -hop.H)

    size = 8 * len(sites)
    spin = list((-sp.I * alpha[0] * alpha[1]).diagonal()) * 2
    assert spin[0] == 1 and spin[1] == -1
    return DomainMatrix(rows, (size, size), ZZ_I), sites, spin


def isolate_doublet(operator, x):
    """Return the unique characteristic factor crossing the energy interval."""
    characteristic = sp.Poly.from_list(
        [ZZ_I.to_sympy(c) for c in operator.charpoly()], x, domain=sp.ZZ
    )
    assert characteristic.eval(0) != 0
    lo, hi = sp.Rational(84119, 50000), sp.Rational(84120, 50000)
    factors = characteristic.factor_list()[1]
    assert all(factor.count_roots(0, lo) == 0 for factor, _ in factors)
    crossing = [(factor, m, factor.count_roots(lo, hi)) for factor, m in factors]
    [(factor, multiplicity, roots)] = [(f, m, n) for f, m, n in crossing if n]
    assert (multiplicity, roots) == (2, 1)
    assert factor.eval(lo) * factor.eval(hi) < 0
    for _ in range(140):
        mid = (lo + hi) / 2
        if factor.eval(lo) * factor.eval(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return factor, lo, hi


def krylov_basis(operator, seed_index, factor):
    size = operator.shape[0]
    vectors = [DomainMatrix({seed_index: {0: QQ_I.one}}, (size, 1), QQ_I)]
    for _ in range(28):
        vectors.append(operator * vectors[-1])
    basis = DomainMatrix.hstack(*vectors)
    relation = basis.nullspace()
    assert relation.shape == (1, 29)
    coefficients = list(relation.to_Matrix().row(0))
    assert coefficients[-1] != 0
    monic = [sp.Rational(c / coefficients[-1]) for c in coefficients]
    polynomial = sp.Poly.from_list(monic[::-1], factor.gens[0])
    assert polynomial.rem(factor).is_zero
    return DomainMatrix.hstack(*vectors[:-1]), monic


def ivr(value):
    rational = sp.Rational(value)
    return iv.mpf(int(rational.p)) / iv.mpf(int(rational.q))


def weights(coefficients, root):
    """Coefficients of the monic Krylov polynomial divided by x - root."""
    result = [iv.mpf(1)]
    for coefficient in reversed(coefficients[1:-1]):
        result.append(ivr(coefficient) + root * result[-1])
    return result[::-1]


def quadratic(gram, coefficients):
    return sum(
        coefficients[i] * coefficients[j] * ivr(sp.re(gram[i, j]))
        for i, j in product(range(len(coefficients)), repeat=2)
    )


def main():
    doubled, sites, spin = cube_operator()
    x = sp.Symbol("x")
    factor, lo, hi = isolate_doublet(doubled, x)
    operator = doubled.convert_to(QQ_I)
    center = 8 * sites.index((1, 1, 1))
    up, up_poly = krylov_basis(operator, center, factor)
    down, down_poly = krylov_basis(operator, center + 1, factor)
    up_adj = DomainMatrix.from_Matrix(up.to_Matrix().H).convert_to(QQ_I)
    down_adj = DomainMatrix.from_Matrix(down.to_Matrix().H).convert_to(QQ_I)
    distances = [sum((coord - 1) ** 2 for coord in site) for site in sites for _ in range(8)]
    radius = DomainMatrix.diag([QQ_I(d) for d in distances], QQ_I)
    spin_z = DomainMatrix.diag([QQ_I(int(s)) for s in spin * len(sites)], QQ_I)
    assert (up_adj * down).is_zero_matrix
    assert (up_adj * spin_z * down).is_zero_matrix

    iv.dps = 80
    root = iv.mpf([ivr(lo).a, ivr(hi).b])
    cu, cd = weights(up_poly, root), weights(down_poly, root)
    norm_up = quadratic((up_adj * up).to_Matrix(), cu)
    norm_down = quadratic((down_adj * down).to_Matrix(), cd)
    assert norm_up > 0 and norm_down > 0
    spin_up = quadratic((up_adj * spin_z * up).to_Matrix(), cu) / norm_up
    spin_down = quadratic((down_adj * spin_z * down).to_Matrix(), cd) / norm_down
    assert spin_up > 0 and spin_down < 0
    rms = iv.sqrt(quadratic((up_adj * radius * up).to_Matrix(), cu) / norm_up)
    assert rms > ivr(sp.Rational("1.35359703897925"))
    assert rms < ivr(sp.Rational("1.35359703897926"))
    print("Full spectrum: lowest positive energy is a doublet in", root / 2)
    print("Projected spin up:", spin_up)
    print("Spin-up rms radius (sites):", rms)


if __name__ == "__main__":
    main()
