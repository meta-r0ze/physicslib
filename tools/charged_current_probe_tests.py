"""Synthetic interface tests. No CKM or PMNS inputs."""
from math import isclose


def gate(i, j, a, b):
    assert isclose(abs(a)**2 + abs(b)**2, 1)
    u = [[int(r == c) for c in range(3)] for r in range(3)]
    u[i][i], u[j][j] = a, a.conjugate()
    u[i][j], u[j][i] = b, -b.conjugate()
    return u


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def probe(u, j):
    z = u[j][j]
    f, g = (1-z.real)/2, (1-(-1j*z).real)/2
    assert abs(complex(1-2*f, 1-2*g)-z) < 1e-12
    escape = sum(abs(u[i][j])**2 for i in range(3) if i != j)
    assert abs(escape - (4*f*(1-f)-z.imag**2)) < 1e-12
    return f, g, escape


def test_current():
    incident, source, load = 25, 1, 4
    reflected = incident*((load-source)/(load+source))**2
    assert reflected == 9
    # First crossing. Same flag and reference, different escape.
    a = gate(0, 2, .6, .8)
    phase = gate(0, 2, .6+.8j, 0)
    assert probe(a, 0)[0] == probe(phase, 0)[0]
    assert probe(phase, 0)[2] == 0
    # Second crossing and ordered product. A preparatory 12 gate fixes e2.
    b = gate(1, 2, 5/13, 12/13)
    for x, y in ((a, b), (gate(0, 2, 5/13, 12/13), gate(1, 2, .6, .8)),
                 (phase, gate(1, 2, .6, .8))):
        t = mul(y, x)
        p, q = probe(x, 0)[2], probe(y, 1)[2]
        assert isclose(abs(t[0][2])**2, p)
        assert isclose(abs(t[1][2])**2, (1-p)*q)
        mu, tau = abs(t[1][2])**2, abs(t[2][2])**2
        assert isclose((mu-tau)/(mu+tau), 2*q-1)
        before = gate(0, 1, .6, .8)
        assert [row[2] for row in mul(t, before)] == [row[2] for row in t]
        for col in zip(*t):
            assert isclose(reflected + sum(16*abs(z)**2 for z in col), incident)
        print('13,23 probes', probe(x, 0), probe(y, 1), 'moduli', abs(t[0][2]), abs(t[1][2]))
    # No small-transfer bound from a fixed axis: full exchange fits too.
    full = gate(0, 2, 0, 1)
    assert probe(full, 0) == (.5, .5, 1)
    # Keep incident power and reserve fixed, vary mismatch.
    for r in (0, .3, .6):
        s, l = 1-r, 1+r
        assert incident*r*r <= reflected
        assert isclose(4*s*l/(s+l)**2, 1-r*r)
    # Rephase an input eigenvector. Every ray and probability is unchanged.
    alt = [[z*(1j if j == 0 else 1) for j, z in enumerate(row)] for row in a]
    for i in range(3):
        for j in range(3):
            assert a[i][0]*a[j][0].conjugate() == alt[i][0]*alt[j][0].conjugate()
    assert probe(a, 0) != probe(alt, 0)
    # Active raising only. Removing the static neutral copy cannot change it.
    for active in (False, True):
        for static_copy in (False, True):
            assert int(active)*int(active or static_copy) == int(active)
    # Common scalar leaves normalized overlaps unchanged. Different frames need not.
    for u in (a, gate(1, 2, .6, .8)):
        m, t = abs(u[1][2])**2, abs(u[2][2])**2
        assert isclose((m-t)/(m+t), (16*m-16*t)/(16*m+16*t))


def adj(u):
    return [[z.conjugate() for z in row] for row in zip(*u)]


def projector(u, j):
    return [[x[j]*y[j].conjugate() for y in u] for x in u]


def test_mass_frames():
    # Fix a nontrivial node and output frame. Solve for an input frame,
    # then verify the overlap trace in the interaction coordinates.
    n = gate(0, 2, .6, .8)
    u = gate(1, 2, .8, .6)
    w = mul(u, mul(gate(0, 2, .6, .8j), gate(0, 1, .6, .8)))
    wc = [[z.conjugate() for z in row] for row in w]
    def quartet(v):
        return (v[0][0]*v[1][1]*(v[0][1]*v[1][0]).conjugate()).imag
    assert quartet(w) == -quartet(wc) != 0
    for v in (w, wc):
        d = mul(adj(n), mul(u, v))
        current = mul(adj(u), mul(n, d))
        for i in range(3):
            for j in range(3):
                assert abs(current[i][j]-v[i][j]) < 1e-12
                rho = mul(n, mul(projector(d, j), adj(n)))
                overlap = mul(projector(u, i), rho)
                assert abs(sum(overlap[k][k] for k in range(3))-abs(w[i][j])**2) < 1e-12


if __name__ == "__main__":
    test_current()
    test_mass_frames()
