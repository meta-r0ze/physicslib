"""Two waves of light and a pair of any momentum in one pulse (`E8Transitions.OutForGood`), by number. No measured number goes in.

One state of light with the bill eps, and the pair with the momenta q and -q, each with the bill 2 E(q). The coupling is s sin(q)^2, as smooth as the theorem asks.
Here m = 1/2. The grid has so many momenta that nothing comes back before the last time.
light: the chance that the light is still there. bound: what is left for good, from a level outside of the band.
"""
import numpy as np

M, N = .5, 2400


def rate(q):
    return np.sqrt(32 * np.sin(q) ** 2 + (M + 8 * (1 - np.cos(q))) ** 2)


def levels(eps, s):
    q = (np.arange(N) + .5) * np.pi / N
    h = s * np.sin(q) ** 2 * np.sqrt(np.pi / N)
    bill = np.diag(np.append(2 * rate(q), eps))
    bill[-1, :-1] = bill[:-1, -1] = h
    e, v = np.linalg.eigh(bill)
    return e, v[-1] ** 2


if __name__ == "__main__":
    top = 2 * rate(np.linspace(0, np.pi, 9999)).max()
    print("band of the pair", round(2 * M, 3), "to", round(top, 3))
    for eps in (.5, .9, 2., 6., 12.):
        for s in (.3, 1.):
            e, w = levels(eps, s)
            chance = [abs(np.sum(w * np.exp(-1j * e * t))) ** 2 for t in (0, 5, 20, 80, 160)]
            out = (e < 2 * M - 1e-6) | (e > top + 1e-6)
            print("eps", eps, "coupling", s, "| light at 0, 5, 20, 80, 160:", *np.round(chance, 4), "| bound", round(float(np.sum(w[out] ** 2)), 4))
