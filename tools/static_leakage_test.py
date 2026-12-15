"""Controls for static_leakage_report.md. No reference data in the operators."""
from pathlib import Path
import re
import numpy as np

I = np.eye(3)
P = I[:, [1, 0, 2]]
indices = np.arange(3)
nxt = (indices+1) % 3


def cyc(k):
    return np.roll(np.diag(k), 1, axis=0)


def wire(d, k, delta=-1, q=(1, 1, 1)):
    d, k, q = (np.asarray(x, complex) for x in (d, k, q))
    # Exercise nonconstant gap factors and both flips, independently of the table.
    y = np.array([1, 2j, -3])
    b = cyc(d[nxt]*y)
    ah = (delta*I + cyc(k)) @ np.diag(q)
    m = b @ np.linalg.solve(cyc(y), ah)
    direct, shifted = d*delta*q, d[nxt]*k*q
    np.testing.assert_allclose(m, np.diag(direct)+cyc(shifted), atol=1e-13)
    h = m @ m.conj().T
    edge = shifted*direct.conj()
    first = cyc(edge) + cyc(edge).conj().T
    base = abs(direct)**2
    np.testing.assert_allclose(h, np.diag(base+np.roll(abs(shifted)**2, 1))+first, atol=1e-12)
    if np.isclose(delta**3, -np.prod(k)):
        np.testing.assert_allclose(np.prod(shifted), -np.prod(direct))
        assert np.linalg.matrix_rank(m) < 3
    return m, h, base, first


def frame(h):
    levels, u = np.linalg.eigh(h)
    assert np.min(np.diff(levels)) > 1e-10
    return u


def read(v):
    a = abs(v)
    angles = np.arctan2(a[0, 1], a[0, 0]), np.arcsin(a[0, 2]), np.arctan2(a[1, 2], a[2, 2])
    j = (v[0, 0]*v[1, 1]*(v[0, 1]*v[1, 0]).conjugate()).imag
    return np.array([*np.degrees(angles), j])


def generator(d, k):
    _, _, base, first = wire(d, k)
    gap = base[None, :]-base[:, None]
    return np.divide(first, gap, out=np.zeros_like(first), where=gap != 0)


def check():
    # Static down, then up. Integers and unit phases are synthetic witnesses.
    d, k = np.array([2, 1, 3]), np.ones(3)
    down, hd, _, _ = wire(d, k)
    print("down columns", down.T.real)
    u, p = np.array([3, 1, 4]), np.array([1j, -1j, 1])
    for label, a, b in (("common", d, k), ("real", u, k),
                        ("complex", u, p), ("conjugate", u, p.conj())):
        up, hu, _, _ = wire(a, b)
        v = frame(hu).conj().T @ frame(hd)
        result = read(v)
        print(label, "up columns", up.T, "angles (deg), J", result)
        if label == "common":
            np.testing.assert_allclose(result, 0, atol=1e-12)
        if label == "complex":
            witness = result
        if label == "conjugate":
            np.testing.assert_allclose(result, witness*[1, 1, 1, -1])
    # Away from resonance only. Verify quadratic angle errors and leading J.
    t = P.T @ (generator(d, k)-generator(u, p)) @ P
    leading = np.degrees(abs(t[[0, 0, 1], [1, 2, 2]]))
    j3 = (t[0, 1]*t[1, 2]*t[0, 2].conjugate()).imag
    print("first derivatives (deg), cubic J", leading, j3)
    errors = []
    for eps in (1/32, 1/64, 1/128):
        v = frame(wire(u, eps*p)[1]).conj().T @ frame(wire(d, eps*k)[1])
        exact = read(v)
        print(eps, "exact", exact)
        errors.append([np.linalg.norm(exact[:3]-eps*leading), abs(exact[3]-eps**3*j3)])
    assert np.all(np.array(errors[1:]) < np.array(errors[:-1])*[0.3, 0.09])
    # Charged lepton with right dressing, then the static vacancy.
    wire(d, k, q=(2j, 1, 1))
    # Dense generation flips on each signed label, with static label 0 absent.
    bank = np.arange(72).reshape(8, 3, 3)+1j
    static = bank.copy()
    static[0] = 0
    light = bank @ np.linalg.inv(cyc([1, 2j, -3])) @ static.conj().transpose(0, 2, 1)
    assert not np.any(light[0]) and np.all(light[1:])
    return witness


def compare(witness):
    # Comparison only. This synthetic example is not a physical prediction.
    root = Path(__file__).parent / "e8p/E8PConstants"
    data = (root / "Experimental.lean").read_text()
    catalog = (root / "Catalog.lean").read_text()
    for key, value in zip(("cabibbo", "ckmS13", "ckmS23", "jarlskog"),
                          [*np.sin(np.radians(witness[:3])), witness[3]]):
        flavor = re.search(r"\." + key + r" => \(([\d.]+), ([\d.]+)\)", catalog).groups()
        ref = re.search(r"\." + key + r" => \[⟨([\d.]+),", data).group(1)
        print(key, "complex control", value, "Flavor", flavor, "reference", ref)


if __name__ == "__main__":
    compare(check())
