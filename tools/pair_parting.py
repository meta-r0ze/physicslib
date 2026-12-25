"""Numerical look, not a proof: does a carrier stay with its empty line if nothing holds them (E8Action.PairHold)?

Both start at one place and each takes the step of E8Action.ForwardStep. Prints the chance that both are at one place after t ticks.
"""
import numpy as np

alpha = [np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]], complex),
         np.array([[0, -1j, 0, 0], [1j, 0, 0, 0], [0, 0, 0, 1j], [0, 0, -1j, 0]]),
         np.diag([1, -1, -1, 1]).astype(complex)]
beta = np.kron(np.array([[0, 1], [1, 0]]), np.eye(2)).astype(complex)
side = 1j * beta @ np.diag([1, 1, -1, -1])

N = 64  # a ring of 64 places: no part comes round in 28 ticks
k = 2 * np.pi * np.fft.fftfreq(N)
K = np.stack(np.meshgrid(k, k, k, indexing="ij"), -1)
c = np.cos(K)
part = lambda x, m: x[..., None, None] * m
step = part(c.mean(-1), np.eye(4)) + 1j * (sum(part(np.sin(K[..., j]) / 3**.5, alpha[j]) for j in range(3))
    + part((2 * c[..., 0] - c[..., 1] - c[..., 2]) / (3 * 2**.5), beta) + part((c[..., 1] - c[..., 2]) / 6**.5, side))

v = np.broadcast_to(np.array([1, 0, 0, 0], complex), (N, N, N, 4)).copy()
print("  t   chance      times t^2  times t^3")
for t in range(1, 29):
    v = np.einsum("...ij,...j->...i", step, v)
    if t % 4 == 0:
        p = (abs(np.fft.ifftn(v, axes=(0, 1, 2))) ** 2).sum(-1)
        print(f"{t:3d}  {(p**2).sum():.6f}  {(p**2).sum()*t**2:9.3f}  {(p**2).sum()*t**3:9.3f}")
