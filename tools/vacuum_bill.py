"""The bill of the full lower waves of matter for each place, on the twelve silent hops (E8Transitions.LoadResponse).
e(m) = - 2 * mean of the rate, with rate^2 = |motion|^2 + (m + even)^2 and m in prices of a hop. Written as c0 + c1 m + c2 m^2 + c3 m^3 + m^4 (A log(1/m) + B).
With m -> m / f the terms go, for each own volume, as w^-4, w^-3, w^-2, w^-1 and w^0. No measured number goes in."""
import numpy as np

SIX = np.array([(0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 1, -1), (1, 0, -1), (1, -1, 0)], float)
X, G = np.polynomial.legendre.leggauss(12)


def parts(k):
    t = k @ SIX.T
    return ((2 * np.sin(t) @ SIX / 2**.5) ** 2).sum(-1), (2 * (1 - np.cos(t))).sum(-1)


def mean(fun, least=1e-5):
    """Over the zone. Boxes halve towards rest; the zone at (pi, pi, pi) is the same as the one at rest."""
    def box(lo, h):
        k = np.array(np.meshgrid(*[lo[i] + h * (X + 1) / 2 for i in range(3)], indexing="ij")).reshape(3, -1).T
        return (fun(*parts(k)) * np.einsum("i,j,k->ijk", G, G, G).ravel()).sum() * (h / 2) ** 3
    corner = np.array(np.meshgrid([0, 1], [0, 1], [0, 1])).reshape(3, -1).T
    def add(lo, h):
        near = min(np.linalg.norm(lo), np.linalg.norm(np.pi - (lo + h)))
        return sum(add(lo + h / 2 * c, h / 2) for c in corner) if h > least and near < 1.01 * h else box(lo, h)
    return sum(add(np.pi / 4 * np.array(c), np.pi / 4) for c in np.ndindex(4, 4, 4)) / np.pi**3


if __name__ == "__main__":
    rate = lambda v, e: np.sqrt(v + e**2)
    c = [-2 * mean(rate), -2 * mean(lambda v, e: e / rate(v, e)), -mean(lambda v, e: v / rate(v, e) ** 3), mean(lambda v, e: v * e / rate(v, e) ** 5)]
    print("c0, c1, c2, c3:", np.round(c, 5))
    log = 1 / (4 * np.pi**2 * (4 * 2**.5) ** 3)
    last = None
    for m in (.4, .2, .1, .05):
        # rate(m) less its first terms, under the mean, so that nothing large cancels
        rest = lambda v, e: -2 * ((v + (m + e) ** 2) ** .5 - rate(v, e) - m * e / rate(v, e) - m**2 * v / rate(v, e) ** 3 / 2 + m**3 * v * e / rate(v, e) ** 5 / 2)
        now = mean(rest, 1e-4) / m**4
        print(f"m {m}: what is left over m^4 {now:.6f}", "" if last is None else f"for each unit of log(1/m) {(now - last) / np.log(2):.6f}, and 1/(4 pi^2 v^3) is {log:.6f}")
        last = now
