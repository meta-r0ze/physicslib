"""One tick in mixed bases on a periodic box. No cut on the link integers.

Input: orthonormal columns of occupied carrier modes and an electric number
eigenstate. Output: overlap with a Slater determinant and link angles (Haar
measure). Angles are coordinates of the *output*, never an applied drive.
Superpose inputs and Fourier transform outputs for successive ticks.

Choices beyond PortCoin and WholeRate: fermionic exterior lift with one slot
per direction, pulse then current-writing shift then electric and square prices.
The reverse kernel is the complex conjugate with incoming/outgoing roles swapped.
"""
from itertools import product
import numpy as np


def pulse(t):
    gram = np.ones((6, 6)) + np.eye(6) - np.eye(6)[np.arange(6) ^ 1]
    w, v = np.linalg.eigh(gram)
    return (v * np.exp(-1j * t * w)) @ v.T


def square_sum(theta):
    return sum(np.cos(theta[..., i] + np.roll(theta[..., j], -1, axis=i)
                      - np.roll(theta[..., i], -1, axis=j) - theta[..., j]).sum()
               for i in range(3) for j in range(i + 1, 3))


def route(occupied, n):
    """The signed fermion permutation and its simultaneous writes. Even ports go negative."""
    lattice = np.arange(n.size // 3).reshape(n.shape[:-1])
    rows = []
    field = n.copy().reshape(-1, 3)
    for a in occupied:
        x, p = divmod(int(a), 6)
        j, positive = divmod(p, 2)
        y = np.roll(lattice, 1 - 2 * positive, axis=j).flat[x]
        field[x if positive else y, j] += 1 - 2 * positive
        rows.append(6 * y + (p ^ 1))
    return rows, field.reshape(n.shape)


def kernel(t, q, g, incoming, n, outgoing, theta):
    """<out,theta|U|in,n>. Expand in occupied ports after the pulse.

    Each row minor implements the antisymmetric lift. For a fixed output
    occupation there is exactly one inverse routing. The order of the
    routed rows retains the permutation sign.
    """
    from itertools import combinations
    if incoming.shape[1] != outgoing.shape[1]:
        return 0j
    waves = np.kron(np.eye(n.size // 3), pulse(t)) @ incoming
    total = 0j
    for a in combinations(range(len(waves)), waves.shape[1]):
        b, m = route(a, n)
        total += (np.linalg.det(waves[list(a)]) * np.linalg.det(outgoing[b]).conjugate()
                  * np.exp(1j * ((theta * m).sum() - q * (m*m).sum() / 2)))
    return total * np.exp(1j * g / q * square_sum(theta))


def test():
    # Arbitrary test arguments, no parameter selection.
    rng = np.random.default_rng(43)
    t, q, g = rng.uniform(size=3)
    c = pulse(t)
    np.testing.assert_allclose(c.conj().T @ c, np.eye(6), atol=1e-13)
    n = np.full((3, 3, 3, 3), 5, dtype=int)
    a = list(range(0, n.size * 2, 2))
    b, m = route(a, n)
    assert np.array_equal(m, n+1)
    back, initial = route(b, m)
    assert back == a and np.array_equal(initial, n)
    assert np.all(np.bincount(np.array(b)//6) == 3)
    # Small box with a genuine transverse plaquette, check the mixed kernel.
    n = np.full((2, 2, 1, 3), 2, dtype=int)
    theta = rng.normal(size=n.shape)
    a = [0, 6]
    b, m = route(a, n)
    basis = np.eye(2*n.size)
    incoming = np.kron(np.eye(4), c.conj().T)[:, a]
    k = kernel(t, q, g, incoming, n, basis[:, b], theta)
    target = np.exp(1j*((theta*m).sum() - q*(m*m).sum()/2 + g/q*square_sum(theta)))
    assert abs(k-target) < 1e-12
    print("Unitary pulse, neutral half filling, inverse writes and two-carrier kernel passed.")


if __name__ == "__main__":
    test()
