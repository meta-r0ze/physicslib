"""Matter that hops by the twelve silent slice roots (`E8Transitions.ClockStep`), by number. No measured number goes in. Rates are in units of the price of one root.

1. turn: each root turns three axes by its reflection as it moves. A root and its opposite turn alike, so the rate is even in the momentum.
2. lift: each root acts by its spin matrix, with the opposite sign for the opposite root. The rate is a cone at long waves.
3. lines: where else the rate of the lift is zero, and what an even term `sum (1 - cos k.r)` adds there.
"""
import itertools
import numpy as np
R = [np.array(v, float) for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2]
P = [r for r in R if tuple(r) > tuple(-r)]
pauli = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1. + 0j, -1])]
ways = [np.array([1., 0, 0]), np.array([1., 1, 0]), np.array([1., 1, 1]), np.array([.3, .5, .8])]
def turn(k): return sum(2 * np.cos(k @ r) * (np.eye(3) - np.outer(r, r)) for r in P)
def lift(k): return sum(2 * np.sin(k @ r) * sum(r[i] * pauli[i] for i in range(3)) / 2 ** .5 for r in P)
def even(k): return sum(2 * (1 - np.cos(k @ r)) for r in P)
if __name__ == "__main__":
    for n in ways:
        n = n / np.linalg.norm(n)
        print("way", n.round(3), "| turn: change of the rates over p^2", [((np.linalg.eigvalsh(turn(p * n)) - np.linalg.eigvalsh(turn(0 * n))) / p ** 2).round(3).tolist() for p in (.05, .1)],
              "| lift: rate over p", [round(np.linalg.eigvalsh(lift(p * n))[1] / p, 4) for p in (.01, .1, .4)])
    for q in ([0, 0, 1], [0, .3, 1], [0, .5, 1], [.5, .5, .5], [1, 1, 1]):
        k = np.pi * np.array(q); print("k / pi", q, "lift", round(np.linalg.eigvalsh(lift(k))[1], 9), "even term", round(even(k), 6))
