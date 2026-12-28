"""The bound pair of `E8Transitions.BoundPair`, by number. No measured number goes in.

Two records of matter with the momenta k and -k, each with the rate of `RootHop` in all three directions, and the saving s / r at the distance r, on a closed grid.
The lowest level by steps that damp the higher ones. By hand, for small s: the pair is (64 / m + 16) / s hops wide, and s^2 / (128 / m + 32) below two free records.
It is measured by the mean of 1 / r. The saving is cut off at half a hop, so a narrow pair is not on the formula.
"""
import numpy as np

N, SIX = 48, np.array([(0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 1, -1), (1, 0, -1), (1, -1, 0)])


def pair(m):
    k = 2 * np.pi * np.fft.fftfreq(N)
    q = np.array(np.meshgrid(k, k, k, indexing="ij"))
    dots = np.tensordot(SIX, q, 1)
    move = np.tensordot(SIX.T / np.sqrt(2), 2 * np.sin(dots), 1)
    return 2 * np.sqrt((move**2).sum(0) + (m + (2 * (1 - np.cos(dots))).sum(0)) ** 2)


def lowest(m, s, rounds=6000):
    x = np.minimum(np.arange(N), N - np.arange(N))
    r = np.sqrt(sum(g**2 for g in np.meshgrid(x, x, x, indexing="ij")))
    save, free = s / np.maximum(r, 0.5), pair(m)
    act = lambda f: np.fft.ifftn(free * np.fft.fftn(f)).real - save * f
    f, inv = np.exp(-r * s / (64 / m + 16)), 1 / (free - 2 * m + s**2 / (128 / m + 32))
    for _ in range(rounds):
        f /= np.linalg.norm(f)
        g = act(f)
        level = (f * g).sum()
        step = np.fft.ifftn(inv * np.fft.fftn(g - level * f)).real
        f = f - 0.5 * step
        if np.linalg.norm(g - level * f) < 1e-7:
            break
    f /= np.linalg.norm(f)
    return level, 1 / (f**2 / np.maximum(r, 0.5)).sum(), np.linalg.norm(act(f) - level * f)


if __name__ == "__main__":
    p = pair(2.0)
    print("the least bill of two free ones is 2 m:", np.isclose(p.min(), 4.0))
    for m, s in ((2.0, 5.0), (2.0, 7.0), (4.0, 4.0), (4.0, 6.0)):
        level, wide, missed = lowest(m, s)
        print(f"m {m} s {s}: below two free ones by {2 * m - level:.4f}, by hand {s**2 / (128 / m + 32):.4f} | wide {wide:.2f}, by hand {(64 / m + 16) / s:.2f} | missed by {missed:.0e}")
