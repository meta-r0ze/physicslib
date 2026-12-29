"""Are two pictures of a load the same for clocks, round trips and echoes? (E8Transitions.OneModel). One line, matter with two walls.
A: a fixed set of places, rest pays f and a hop pays f at each end. B: 1/f times as many places at the load, and rest and hop pay f once.
All rates of a closed ring with a load are compared: they hold each clock, each round trip and each echo. No measured number goes in."""
import numpy as np
from scipy.sparse import coo_matrix, kron
from scipy.sparse.linalg import eigsh

C, M = 1.0, 1.0


def total(f, hop, mass):
    """f at the places, hop at the links (i, i + 1) of a ring. The even part of a hop is there so that no second kind of matter is left."""
    n = len(f)
    i = np.arange(n)
    j = (i + 1) % n
    step = coo_matrix((hop, (i, j)), (n, n))
    move = (step - step.T) * (-0.5j)
    even = coo_matrix((mass * f, (i, i)), (n, n)) + coo_matrix((hop, (i, i)), (n, n)) * .5 + coo_matrix((np.roll(hop, 1), (i, i)), (n, n)) * .5 - (step + step.T) * .5
    return (kron(move, [[0, 1], [1, 0]]) + kron(even, [[1, 0], [0, -1]])).tocsc()


def rates(h, k=8):
    e = eigsh(h, k=2 * k + 6, sigma=0.0, which="LM", return_eigenvectors=False)
    return np.sort(e[e > 0])[:k]


def share(x):
    return 1 - .4 * np.exp(-((x - .5) / .08) ** 2)


for n in (400, 800, 1600, 3200):
    x = np.arange(n) / n
    mass = 20 / n
    fa = share(x)
    a = rates(total(fa, fa * np.roll(fa, -1), mass)) * n
    fine = np.linspace(0, 1, 200001)
    count = np.concatenate([[0], np.cumsum((1 / share(fine[1:]) + 1 / share(fine[:-1])) / 2 * np.diff(fine))])
    nb = round(n * count[-1])
    xb = np.interp(np.arange(nb) / nb * count[-1], count, fine)
    fb = share(xb)
    b = rates(total(fb, np.sqrt(fb * np.roll(fb, -1)), mass)) * n
    print(f"places {n} and {nb}: rates A {np.round(a[:5], 3)}, B {np.round(b[:5], 3)}, largest difference {np.max(np.abs(b / a - 1)):.1e}")
