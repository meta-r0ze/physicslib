"""The field of a unit charge on the twelve silent links (`E8Transitions.OneNumber`), by number. No measured number goes in.

The depth G around one unit solves: the sum over the twelve links of G(here) - G(there) = 1 at the charge. At the distance r it should go as 1 / (8 pi r).
It is found on closed grids, and the size of the grid is taken out with two of them. Along the ways (1,0,0), (1,1,0) and (1,1,1).
"""
import numpy as np

SIX = np.array([(0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 1, -1), (1, 0, -1), (1, -1, 0)])


def depth(n):
    k = 2 * np.pi * np.fft.fftfreq(n)
    cost = np.zeros((n, n, n))
    for a in SIX:
        cost += 2 * (1 - np.cos(a[0] * k[:, None, None] + a[1] * k[None, :, None] + a[2] * k[None, None, :]))
    flat = cost < 1e-9
    cost[flat] = 1
    g = 1 / cost
    g[flat] = 0
    return np.fft.ifftn(g).real


if __name__ == "__main__":
    small, large = depth(96), depth(192)
    for way in ((2, 0, 0), (1, 1, 0), (2, 2, 2)):
        row = []
        for s in (2, 3, 4, 6, 8):
            p = tuple(s * w for w in way)
            r = np.sqrt(sum(x * x for x in p))
            # the closed grid adds a constant that goes as one over its size, and a term r^2 over its volume
            shift = 2 * large[p] - small[p]
            row.append(f"r {r:.1f}: {8 * np.pi * r * shift:.4f}")
        print(way, "8 pi r G:", "  ".join(row))
