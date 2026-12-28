"""How round is matter on each choice of hops (`E8Transitions.WhichHop`), by number. No measured number goes in.

The hop by a root of the length L has the price a (L = 1) or b (L = sqrt 2), a spin matrix of its direction, and an even term as large as the odd one.
Each choice has the speed one at long waves. Printed: (rate / momentum - 1) / momentum^2 along (1,0,0), (1,1,0), (1,1,1). Three equal numbers are round to this order.
"""
import itertools
import numpy as np
V = [np.array(v, float) for v in itertools.product((-1, 0, 1), repeat=3)]
ONE = [r for r in V if abs(r).sum() == 1]
TWO = [r for r in V if abs(r).sum() == 2]


def parts(k, a, b):
    odd = sum(a * np.sin(k @ r) * r for r in ONE) + sum(b * np.sin(k @ r) * r / 2 ** .5 for r in TWO)
    even = sum(a * (1 - np.cos(k @ r)) for r in ONE) + sum(b * (1 - np.cos(k @ r)) for r in TWO)
    return np.linalg.norm(odd), np.hypot(np.linalg.norm(odd), even)


if __name__ == "__main__":
    p = .1
    for name, a, b in (("the twelve alone", 0, 1 / (4 * 2 ** .5)), ("the rates of FixedWalk (forward + backward 1/6, silent sqrt2/12)", 1 / 6, 2 ** .5 / 12), ("axis hops alone", .5, 0)):
        rows = [[(x / p - 1) / p ** 2 for x in parts(p * np.array(n) / np.linalg.norm(n), a, b)] for n in ([1, 0, 0], [1, 1, 0], [1, 1, 1])]
        print(name, "| odd part", [round(r[0], 4) for r in rows], "| no mass, with the even term", [round(r[1], 4) for r in rows])
