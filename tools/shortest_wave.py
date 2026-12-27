"""Numerical look, not a proof: the shortest wave of light at the price 1/3 (E8Action.ShortestWave).

A closed lattice of L^3 places with a phase and a rate on each link along an axis. The rule is that of E8Action.TickLight ("small phases"), or the
one with the cosine of the phase around a square, as in E8Action.WholeRate ("cosine"), for the mean field and not for amplitudes.
1. One closed square of flux, with no charge: the part of the rate in the shortest wave, against (1 + 2 n) 4 m q / L^3.
2. A charge that hops: the push on the shortest wave for closed ways.
3. Prices just below 1/3: the largest rate.
4. The shortest wave alone with the cosine: the largest rate from a small and from a large start.
"""
import math

import numpy as np

q = 4 * np.pi / 137.036 / 3**.5
up = lambda A, i: np.roll(A, -1, i)
down = lambda A, i: np.roll(A, 1, i)


def cost(A, f):
    out = np.zeros_like(A)
    for i in range(3):
        for j in range(i):
            s = f(A[i] + up(A[j], i) - up(A[i], j) - A[j])  # around the square on i and j
            out[j] += down(s, i) - s
            out[i] += s - down(s, j)
    return out


def tick(A, E, g, f):
    A = A + E
    return A, E - g * cost(A, f)


def signs(L):
    x = np.arange(L)
    return (-1.0) ** (x[:, None, None] + x[None, :, None] + x[None, None, :])


def corner(F):
    c = (F * signs(F.shape[1])).sum((1, 2, 3))
    return c - c.mean()


def square(L, m):
    E = np.zeros((3, L, L, L))
    E[0, 0, 0, 0] += m * q
    E[1, 1 % L, 0, 0] += m * q
    E[0, 0, 1 % L, 0] -= m * q
    E[1, 0, 0, 0] -= m * q
    return np.zeros_like(E), E


small, cosine = (lambda x: x), np.sin
if __name__ == "__main__":
    print("1. one closed square of flux, one unit. Largest rate anywhere / the same in the shortest wave / (1 + 2n) 4 q / L^3 between two axes")
    for L in (4, 6, 8, 5):
        for name, f in (("small phases", small), ("cosine", cosine)):
            A, E = square(L, 1)
            out = []
            for n in range(1, 20001):
                A, E = tick(A, E, 1 / 3, f)
                if n in (10, 100, 1000, 20000) and (n < 20000 or L < 8):
                    c = corner(E) / L**3 if L % 2 == 0 else np.zeros(3)
                    out.append(f"n={n}: {abs(E).max():.3f} / {abs(c[0] - c[1]):.3f} / {(1 + 2 * n) * 4 * q / L**3:.3f}")
                if n == 1000 and L == 8:
                    break
            print(f"  L={L} {name:12}", "  ".join(out))
    print("2. push 2 c(A) + c(E) of the shortest wave after a closed way of one charge, in units of q, sign of the tick taken off")
    for way in ([1, -1], [1, 2, -1, -2], [1, 2, 3, -1, -2, -3], [1, 1, 2, 2, 3, 3, -1, -1, -2, -2, -3, -3]):
        A = np.zeros((3, 6, 6, 6))
        E, x = np.zeros_like(A), [0, 0, 0]
        for a in way:
            j = abs(a) - 1
            if a > 0:
                E[(j, *x)] -= q
                x[j] = (x[j] + 1) % 6
            else:
                x[j] = (x[j] - 1) % 6
                E[(j, *x)] += q
            A, E = tick(A, E, 1 / 3, small)
        print("  way", way, np.round((-1) ** len(way) * (2 * corner(A) + corner(E)) / q, 6))
    print("3. just below 1/3, L = 4, a square of flux, 100000 ticks: largest rate, small phases")
    for d in (0, 1e-6, 1e-4, 1e-2):
        A, E = square(4, 1)
        top = 0
        for n in range(100000):
            A, E = tick(A, E, 1 / 3 - d, small)
            top = max(top, abs(E).max())
        print(f"  1/3 - g = {d:.0e}: {top:.3f}")
    print("4. the shortest wave alone, sizes (1, -1, 0) y: largest rate in 10^6 ticks")
    for v0 in (1e-4, 1e-3, 1e-2, .1, .3, .6, 1., 2.):
        res = []
        for g in (1 / 3, .30):
            y, v, top = 0.0, v0, 0.0
            for n in range(1000000):
                y += v
                v -= 2 * g * (math.sin(4 * y) + math.sin(2 * y))
                top = max(top, abs(v))
            res.append(f"g={g:.3f}: {top:.4f}")
        print(f"  start {v0:g}: ", "  ".join(res), f"  root of the start {v0**.5:.4f}")
