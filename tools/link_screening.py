"""How far apart are the pull of two charges far away and the price on the links (`E8Transitions.TwoStrengths`)? By number. No measured number goes in.

The lower waves of matter on the twelve silent hops are full. A field across them mixes in the upper waves and so adds to the weight of the field:
1 / alpha (far) = 1 / alpha (links) + shift. shift = 4 pi v chi, with v = 4 sqrt 2 the speed at the price 1 of a hop,
and chi = the sum over all momenta of 2 |<upper| dH/dk |lower>|^2 / (2 rate)^3. One kind of matter, of one unit of charge.
In smooth space the shift goes as (2 / 3 pi) log (1 / m), so what is left after this is a number of the lattice.
"""
import numpy as np

SIX = np.array([(0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 1, -1), (1, 0, -1), (1, -1, 0)], float)
S = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
A = np.array([np.kron(np.array([[1, 0], [0, -1]]), s) for s in S])
B = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2))


def weight(k, m):
    x = k @ SIX.T
    move, even = 2 * np.sin(x) @ SIX / 2**.5, m + (2 * (1 - np.cos(x))).sum(-1)
    w = np.sqrt((move**2).sum(-1) + even**2)
    # with n = (move, even) / w the part between the bands is that of dn across n, two spins: 2 |dH across|^2
    d_move = np.einsum("pa,ai,aj->pij", 2 * np.cos(x), SIX, SIX) / 2**.5
    d_even = np.einsum("pa,ai->pi", 2 * np.sin(x), SIX)
    d = np.concatenate([d_move, d_even[:, :, None]], -1)
    n = np.concatenate([move, even[:, None]], -1) / w[:, None]
    along = np.einsum("pij,pj->pi", d, n)
    across = (d**2).sum(-1) - along**2
    return 2 * (2 * across.mean(-1)) / (2 * w) ** 3


def slow(k, m):
    """The same with matrices, as a check."""
    x = SIX @ k
    h = sum(c * a for c, a in zip(2 * np.sin(x) @ SIX / 2**.5, A)) + (m + (2 * (1 - np.cos(x))).sum()) * B
    e, u = np.linalg.eigh(h)
    total = 0
    for i in range(3):
        d = sum(c * a for c, a in zip((2 * np.cos(x) * SIX[:, i]) @ SIX / 2**.5, A)) + (2 * np.sin(x) * SIX[:, i]).sum() * B
        total += (abs(u[:, 2:].conj().T @ d @ u[:, :2]) ** 2).sum()
    return 2 * total / 3 / (e[3] - e[0]) ** 3


def shift(m, n=14):
    """All momenta, in shells of boxes that halve towards rest. The two zones of the cube are alike, so one half of it counts."""
    x, g = np.polynomial.legendre.leggauss(n)
    total, size = 0.0, np.pi
    corner = np.array(np.meshgrid([0, 1], [0, 1], [0, 1])).reshape(3, -1).T
    # the zone at (pi, pi, pi) is the same as the one at rest: use |k|_1 < 3 pi / 2 through the full cube and weights by halves
    def box(lo, h):
        p = [lo[i] + h * (x + 1) / 2 for i in range(3)]
        k = np.array(np.meshgrid(*p, indexing="ij")).reshape(3, -1).T
        w = np.einsum("i,j,k->ijk", g, g, g).ravel() * (h / 2) ** 3
        return k, w
    def add(lo, h, depth):
        near = np.minimum(np.linalg.norm(np.maximum(lo, 0)), np.linalg.norm(np.maximum(np.pi - (lo + h), 0)))
        if depth and h > 0.25 * m and near < 1.01 * h:
            return sum(add(lo + h / 2 * c, h / 2, depth - 1) for c in corner)
        k, w = box(lo, h)
        return (weight(k, m) * w).sum()
    # by the signs of k all eight parts of the cube are alike
    total = 8 * sum(add(np.pi / 2 * c, np.pi / 2, 40) for c in corner) / (2 * np.pi) ** 3 / 2
    return 4 * np.pi * 4 * 2**.5 * total


def near(mr, z=137.036):
    """The pull at the distance r over the far pull, in smooth space, for the far strength 1 / z and light matter of the mass m."""
    x = 1 + np.geomspace(1e-9, 60 / mr, 200001)
    f = np.exp(-2 * mr * x) * (1 + 1 / (2 * x**2)) * np.sqrt(x**2 - 1) / x**2
    return 1 + 2 / (3 * np.pi * z) * ((f[1:] + f[:-1]) / 2 * np.diff(x)).sum()


if __name__ == "__main__":
    k = np.array([.3, .5, -.2])
    print("check of the weight:", np.isclose(slow(k, .4), weight(k[None], .4)[0]))
    for m in (1.0, .1, .01, .001, 1e-4, 1e-6):
        s = shift(m)
        print(f"m {m:g}: 1/alpha far less 1/alpha on the links {s:.4f}, less (2 / 3 pi) log (1 / m): {s - 2 / (3 * np.pi) * np.log(1 / m):.4f}")
    print(f"the pull at the own length of a minimal defect, 1 / 137 of the length of the lightest charge: {near(1 / 137.036):.5f} times the far one")
