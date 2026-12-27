"""Numerical look, not a proof: one charge, its opposite at rest, and the numbers on the links (E8Transitions.PortPrice).

The smallest closed world: one place. Each hop ends where it starts and writes one unit on one of three links. There are no squares, so the price of
the numbers, exp(-i q n^2 / 2) in each tick, is the whole price, and the three numbers are the three even parts of the flux (E8Action.FluxParts).
A second look at one axis: a ring of L links. There the numbers follow from the place on the unrolled ring.

What is printed: the mean of the price number (sum of squares) and of its square, and the weight that was cut off at the edge of the box.
Nothing here comes back because of the box: what reaches the edge is dropped and counted.
"""
import sys

import numpy as np

# the impedance of E8Substrate and the unit of WholeRate, q = 4 pi / (Z sqrt 3)
Z = 43 * np.pi + 2 + 334 / (32**3 * 5 * 172) + 1 / (31 * 6 * 43**2) - 1 / 167 - 2 / 43
UNIT = 4 * np.pi / Z / 3**.5


def one_place(u, e, o, q, ticks, box, report):
    size = 2 * box + 1
    n = np.arange(-box, box + 1)
    phase = np.exp(-1j * np.mod(q * n**2 / 2, 2 * np.pi)).astype(np.complex64)
    square = (n[:, None, None]**2 + n[None, :, None]**2 + n[None, None, :]**2).astype(float)
    a = np.zeros((6, size, size, size), np.complex64)
    a[0, box, box, box] = 1
    A, D, F = np.complex64((u - e) / 6), np.complex64((e + o) / 2), np.complex64((e - o) / 2)
    for t in range(1, ticks + 1):
        s = A * a.sum(0)
        b = np.zeros_like(a)
        for i in range(6):
            r = s + D * a[i] + F * a[i ^ 1]
            j, down = i // 2, i % 2 == 0  # a hop along an axis takes one unit off its link
            to = [slice(None)] * 3
            fr = [slice(None)] * 3
            to[j], fr[j] = (slice(0, -1), slice(1, None)) if down else (slice(1, None), slice(0, -1))
            b[i ^ 1][tuple(to)] = r[tuple(fr)]
        a = b * phase[:, None, None] * phase[None, :, None] * phase[None, None, :]
        if t in report:
            p = (np.abs(a)**2).sum(0).astype(float)
            print(f"  tick {t}: mean {(p * square).sum():9.3f}  mean of the square {(p * square**2).sum():11.1f}  cut off {1 - p.sum():.1e}")


def ring(L, turn, q, ticks, box):
    y = np.arange(-box, box + 1)
    w = y // L
    x = y - L * w
    price = L * w * w + x * (2 * w + 1.)
    phase = np.exp(-1j * np.mod(q * price / 2, 2 * np.pi))
    stay, go = np.cos(turn), 1j * np.sin(turn)
    a = np.zeros((2, 2 * box + 1), complex)
    a[0, box] = 1
    top, edge = [], 0
    for _ in range(ticks):
        up, down = stay * a[0] + go * a[1], stay * a[1] + go * a[0]
        b = np.zeros_like(a)
        b[1, 1:], b[0, :-1] = up[:-1], down[1:]
        a = b * phase
        p = (np.abs(a)**2).sum(0)
        top.append(p @ price)
        edge = max(edge, 1 - p.sum())
    return [round(max(top[i * ticks // 4:(i + 1) * ticks // 4]), 1) for i in range(4)], edge


if __name__ == "__main__":
    long = "--long" in sys.argv
    ticks, box = (400, 40) if long else (120, 24)
    report = [1, 2, 3, 4, 5, ticks // 4, ticks // 2, 3 * ticks // 4, ticks]
    m = lambda mu: (np.exp(-1j * mu), -np.exp(1j * mu), -np.exp(1j * mu))
    for name, c, q in (("grover, no price", (1, -1, -1), 0), ("grover", (1, -1, -1), UNIT), ("onward * grover", (1, -1, 1), UNIT),
                       ("mass angle 0.5", m(.5), UNIT), ("mass angle 1.2", m(1.2), UNIT)):
        print(name)
        one_place(*c, q, 60 if q == 0 and long else 20 if q == 0 else ticks, 60 if q == 0 and long else box, [1, 2, 3, 4, 5, 20, 60] if q == 0 else report)
    print("one axis, ring of L links: the largest mean in each quarter of 8000 ticks, and the weight cut off")
    for L in (1, 3, 6):
        for turn in (.5, 1.2):
            top, edge = ring(L, turn, UNIT, 8000, 400)
            print("  L", L, "turn", turn, [float(v) for v in top], f"{edge:.1e}")
    for name, q in (("4 pi", 4 * np.pi), ("4 pi / 5", 4 * np.pi / 5)):
        top, edge = ring(1, 1.2, q, 800, 900)
        print("  L 1 turn 1.2 at the unit", name, [float(v) for v in top], f"{edge:.1e}")
