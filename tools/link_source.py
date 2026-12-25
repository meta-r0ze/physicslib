"""Numerical look, not a proof: a charge goes round a closed square, and each hop writes on its link (E8Action.LinkSource).

Prints the size of what is written, and of its part that stands still: for the step in long waves, and for the exact step of E8Action.ForwardStep.
"""
import numpy as np

alpha = [np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]], complex),
         np.array([[0, -1j, 0, 0], [1j, 0, 0, 0], [0, 0, 0, 1j], [0, 0, -1j, 0]]),
         np.diag([1, -1, -1, 1]).astype(complex)]
beta = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2)).astype(complex)
side = 1j * beta @ np.diag([1, 1, -1, -1])


def turn(k, exact):
    c = np.cos(k)
    t = sum(np.sin(k[j]) / 3**.5 * alpha[j] for j in range(3))
    return t + exact * ((2 * c[0] - c[1] - c[2]) / (3 * 2**.5) * beta + (c[1] - c[2]) / 6**.5 * side)


def still(F, K, exact):
    t = turn(K / 2, exact)
    return (F - t @ F @ t / (np.trace(t @ t).real / 4)) / 2


def way(hops, K, mix):
    x, F = np.zeros(3), np.zeros((4, 4), complex)
    for j, s in hops:
        e = s * np.eye(3)[j]
        F = F - s * np.exp(-1j * K @ (x + e / 2)) * alpha[j] @ mix[j]
        x = x + e
    return F


same = [beta] * 3
third = [np.cos(2 * np.pi * j / 3) * beta + np.sin(2 * np.pi * j / 3) * side for j in range(3)]
square = [(0, 1), (1, 1), (0, -1), (1, -1)]
print("momentum  mix for the axes    written   still, long waves   still, exact")
for s in (.1, .03, .01):
    K = s * np.array([1., .7, -.4])
    for name, mix in (("same", same), ("a third apart", third)):
        F = way(square, K, mix)
        print(f"{s:8.2f}  {name:14s} {np.linalg.norm(F):12.2e} {np.linalg.norm(still(F, K, 0)):16.2e} {np.linalg.norm(still(F, K, 1)):16.2e}")
