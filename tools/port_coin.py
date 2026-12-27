"""Numerical look, not a proof: the unitaries on the six ways of a charge (E8Action.PortCoin, E8Action.PortRegister).

1. How many numbers commute with the slice reflections, with the inversion, and with all exchanges.
2. The exchange by all six reflections: its three phases and its distance from the Grover coin.
3. The waves of the family, and the speeds of the second mixer along an axis and along the diagonal.
4. The free walk of four components inside twelve dimensions: the smallest stretch of the map, over many waves.
5. The walk that turns the spin: its phases against the formula.
"""
import itertools

import numpy as np

from joint_step import BACK, WAYS, part

F = np.eye(6)[BACK]
P = np.ones((6, 6)) / 6
E, O = (np.eye(6) + F) / 2 - P, (np.eye(6) - F) / 2


def coin(u, e, o):
    return u * P + e * E + o * O


def hop(k):
    S = np.zeros((6, 6), complex)
    for i, (j, a) in enumerate(WAYS):
        S[BACK[i], i] = np.exp(1j * a * k[j])
    return S


def perm(f):
    M = np.zeros((6, 6))
    for i, w in enumerate(WAYS):
        M[WAYS.index(f(w)), i] = 1
    return M


def free_numbers(gens, extra=1):
    n = 6 * extra
    rows = [np.kron(g, np.eye(n)) - np.kron(np.eye(n), g.T) for g in gens]
    s = np.linalg.svd(np.vstack(rows))[1]
    return int((s < 1e-9).sum())


def symmetry():
    swap = [perm(lambda w, i=i, j=j, b=b: ({i: j, j: i}.get(w[0], w[0]), w[1] * (b if w[0] in (i, j) else 1))) for i, j in ((0, 1), (0, 2), (1, 2)) for b in (1, -1)]
    print("free numbers: slice reflections", free_numbers(swap), " with the inversion", free_numbers(swap + [F]),
          " all exchanges", free_numbers([np.eye(6)[list(p)] for p in itertools.permutations(range(6))][:200]))
    print("sum of the reflections has the values", sorted({int(round(v)) for v in np.linalg.eigvalsh(sum(swap))}))


def pulses():
    grover = 2 * P - np.eye(6)
    best = min((np.sqrt(max(0, 2 * 6 - 2 * abs(np.trace(coin(np.exp(-6j * t), 1, np.exp(-2j * t)).conj().T @ grover)))), t) for t in np.linspace(0, np.pi, 20001))
    print("nearest to the Grover coin, up to a phase: distance", round(best[0], 4), "at the time", round(best[1], 4), "(two unitaries are at most", round(12**.5, 4), "apart)")


def waves():
    k, mu = np.array([.5, 1.1, -.3]), .4
    c = np.cos(k)
    w = lambda G, k: np.sort(np.cos(np.angle(np.linalg.eigvals(hop(k) @ G))))
    print("coin with the angle mu: cos w =", np.round(w(coin(np.exp(-1j * mu), -np.exp(1j * mu), -np.exp(1j * mu)), k), 5), " cos mu mean", round(np.cos(mu) * c.mean(), 5))
    print("second mixer: -cos w =", np.round(-w(coin(1, -1, 1), k), 5), " zeros of the derivative", np.round(np.roots([3, -2 * c.sum(), c[0] * c[1] + c[0] * c[2] + c[1] * c[2]]).real, 5))
    for name, v in (("axis", np.array([1, 0, 0.])), ("diagonal", np.ones(3) / 3**.5)):
        q = 1e-2 * v
        print("speeds of the second mixer along the", name, np.round(np.sort(np.arccos(np.clip(-w(coin(1, -1, 1), q), -1, 1)) / 1e-2)[:5], 3))


def twelve():
    rng = np.random.default_rng(0)
    T = np.kron(np.ones((6, 1)) / 6**.5, np.eye(2))
    a = np.hstack([np.eye(2), np.eye(2)]) / 2**.5
    low, off = 9, 0
    for k in rng.uniform(-np.pi, np.pi, (20000, 3)):
        W = sum(np.exp(1j * b * k[j]) * part(j, b) for j, b in WAYS)
        S = np.kron(hop(k), np.eye(2))
        J = T @ a - S @ T @ a @ W
        U = S @ np.kron(2 * P - np.eye(6), np.eye(2))
        off = max(off, np.abs(U @ J - J @ W).max())
        low = min(low, np.linalg.svd(J)[1].min() / np.sqrt(2 * (1 - np.cos(k).mean()**2)))
    print("walk inside twelve dimensions: rule kept to", off, "; smallest stretch", round(low, 4), "(it may be zero at single waves)")


def spin():
    s = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
    th, k = .7, np.array([.5, 1.1, -.3])
    S = np.zeros((12, 12), complex)
    for i, (j, a) in enumerate(WAYS):
        S[2 * BACK[i]:2 * BACK[i] + 2, 2 * i:2 * i + 2] = np.exp(1j * a * k[j]) * (np.cos(th) * np.eye(2) + 1j * a * np.sin(th) * s[j])
    c = np.cos(np.angle(np.linalg.eigvals(S @ np.kron(2 * P - np.eye(6), np.eye(2)))))
    m, r = np.cos(th) * np.cos(k).mean(), np.sin(th) / 3 * np.sqrt((np.sin(k)**2).sum())
    print("walk that turns the spin: cos w =", np.round(np.sort(c), 4), " formula", round(m - r, 4), round(m + r, 4))


if __name__ == "__main__":
    symmetry()
    pulses()
    waves()
    twelve()
    spin()
