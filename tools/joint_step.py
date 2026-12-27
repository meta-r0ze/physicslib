"""Numerical look, not a proof: matter and its links in one step (E8Action.JointStep).

1. The parts of ForwardStep.walk: their ranks, the overlap of two axes, and the largest change of the norm at a square with the phase -1.
2. The step that holds the direction: its phases at a wave, against arccos of the mean cosine.
3. How much of a carrier leaves the sector of the free waves: phases that stay, one link with one unit more, and a steady field.
4. The step on Spin with one axis for each tick: its phases for three ticks, and its speed.
"""
import itertools

import numpy as np

one = np.eye(4)
WAYS = [(j, a) for j in range(3) for a in (1, -1)]
BACK = [1, 0, 3, 2, 5, 4]


def five(p, g, h):
    a, b, c = p
    return np.array([[c, a - 1j * b, g - 1j * h, 0], [a + 1j * b, -c, 0, g - 1j * h],
                     [g + 1j * h, 0, -c, -a + 1j * b], [0, g + 1j * h, -a - 1j * b, c]])


alpha = [five(np.eye(3)[j], 0, 0) for j in range(3)]
beta, side = five([0] * 3, 1, 0), five([0] * 3, 0, 1)


def part(j, a):
    return .5 * (one / 3 + a * alpha[j] / 3**.5 + 1j * ([2, -1, -1][j] / (3 * 2**.5) * beta + [0, 1, -1][j] / 6**.5 * side))


def parts():
    W = {w: part(*w) for w in WAYS}
    k = np.array([.3, -.8, 1.1])
    U = sum(np.exp(1j * a * k[j]) * W[j, a] for j, a in WAYS)
    print("walk: unitary to", np.abs(U.conj().T @ U - one).max())
    print("ranks of the six parts", [int(np.linalg.matrix_rank(W[w])) for w in WAYS])
    P = W[0, 1].conj().T @ W[1, 1]
    s = np.linalg.svd(P)[1]
    print("overlap of two axes: singular values", np.round(s, 6))
    print("square with the phase -1: the norm squared is from", round(1 - 2 * s[0], 6), "to", round(1 + 2 * s[0], 6), "; example in Lean", (21 + 3**.5) / 18)


def spectrum():
    rng = np.random.default_rng(1)
    for _ in range(2):
        k = rng.uniform(-3, 3, 3)
        S = np.zeros((6, 6), complex)
        for i, (j, a) in enumerate(WAYS):
            S[BACK[i], i] = np.exp(1j * a * k[j])
        e = np.linalg.eigvals(S @ (np.ones((6, 6)) / 3 - np.eye(6)))
        print("phases", np.round(np.sort(np.angle(e)), 5), " arccos of the mean", round(float(np.arccos(np.cos(k).mean())), 5))


def leave(L=12, unit=.053):
    rng = np.random.default_rng(0)
    x = np.arange(L) - L // 2
    g = np.exp(-(x**2) / 6.)
    start = np.tile(g[:, None, None] * g[None, :, None] * g[None, None, :], (6, 1, 1, 1)).astype(complex)
    start /= np.linalg.norm(start)

    def shift(p, A):
        o = np.zeros_like(p)
        for i, (j, a) in enumerate(WAYS):
            o[BACK[i]] = np.roll(p[i] * np.exp(1j * A[j]), 1, j) if a > 0 else np.roll(p[i] * np.exp(-1j * np.roll(A[j], 1, j)), -1, j)
        return o

    def step(p, A):
        return shift(2 * p.mean(0)[None] - p, A)

    def outside(p, A):
        even = lambda q: np.broadcast_to(q.mean(0), q.shape)
        r = p.copy()
        for _ in range(3000):
            r = r - even(r)
            r = r - shift(even(shift(r, A)), A)
        return np.linalg.norm(r)**2

    for name in ("phases that stay", "one unit on one link", "one unit for each tick along x"):
        A = .3 * rng.standard_normal((3, L, L, L)) if name == "phases that stay" else np.zeros((3, L, L, L))
        p = step(start, A)
        for n in range(20):
            if name == "one unit on one link" and n == 3:
                A[0, L // 2, L // 2, L // 2] += unit
            if name == "one unit for each tick along x":
                A[0] += unit
            p = step(p, A)
        print(f"{name}: norm {np.linalg.norm(p):.12f}, weight outside the sector {outside(p, A):.2e}")


def axes():
    def three(k):
        U = one
        for j in range(3):
            U = U @ (np.cos(k[j]) * one + 1j * np.sin(k[j]) * alpha[j])
        return U
    k = np.array([.7, -.4, 1.2])
    c, s = np.prod(np.cos(k)), np.prod(np.sin(k))
    print("three ticks: phases", np.round(np.sort(np.abs(np.angle(np.linalg.eigvals(three(k))))), 5), " formula", np.round(np.sort(np.arccos([c + s, c - s])), 5))
    for v in itertools.islice(np.eye(3), 1):
        w = np.abs(np.angle(np.linalg.eigvals(three(1e-3 * v)))).max() / 1e-3
        print("speed for each tick", round(w / 3, 6), " against", round(3**-.5, 6), "for the walk")


if __name__ == "__main__":
    parts()
    spectrum()
    leave()
    axes()
