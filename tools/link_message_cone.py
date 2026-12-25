"""Numerical look, not a proof: do the messages of E8Transitions.LinkMessage give light?

States: six directions r (the axes of space) and two signed polarizations m at a right angle to each: 12.
One tick: mix at the site, then go one step along r. The mixing serves all directions of the cube alike,
is real, and gives back the start when used twice. The 12 states are four triples:
  E = sum of m,  B = sum of r x m,  and the symmetric parts S (even) and A (odd).
So the mixing is one sign for each triple. An overall sign does nothing new, so the sign of E is +.
No number is fitted. Prints the speeds, in steps for each mixing, of the waves
that are slow at long wavelength. A step r is one hop and takes two ticks (LinkMessage.goes), so 0.50 here is 1/4 hop for each tick.

The second part is the step of matter (ParticleAction.MatterStep): four states, one for each corner, a mixing that serves the
corners alike, and then each its own way. Prints speeds in hops for each tick."""
import itertools
import numpy as np

e = np.eye(3)
states = [(s * e[i], e[j]) for i in range(3) for s in (1, -1) for j in range(3) if j != i]


def projector(f):
    rows = np.array([np.ravel(f(r, m)) for r, m in states])
    u, s, _ = np.linalg.svd(rows, full_matrices=False)
    u = u[:, s > 1e-9]
    return u @ u.T


E = projector(lambda r, m: m)
B = projector(np.cross)
S = projector(lambda r, m: np.outer(r, m) + np.outer(m, r))
A = np.eye(12) - E - B - S
assert [round(np.trace(x)) for x in (E, B, S, A)] == [3, 3, 3, 3]
other = np.random.default_rng(1).normal(size=3)
dirs = {"axis": [1, 0, 0], "face": [1, 1, 0], "body": [1, 1, 1], "other": other}
size = 0.01
for signs in itertools.product((1, -1), repeat=3):
    C = E + sum(s * x for s, x in zip(signs, (B, S, A)))
    print("kept:", "E", *[n for n, s in zip("BSA", signs) if s > 0])
    for name, d in dirs.items():
        k = size * np.array(d) / np.linalg.norm(d)
        w = np.angle(np.linalg.eigvals(np.diag([np.exp(-1j * r @ k) for r, _ in states]) @ C))
        slow = np.sort(np.abs(w[np.abs(w) < 0.1])) / size
        print(f"  {name:6s}", " ".join(f"{x:.2f}" for x in slow))

corners = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2


def spin_mixing(t):
    """The carriers turn as the units 1, i, j, k. What serves them alike is a turn from the right about i + j + k."""
    a, b = np.cos(t), np.sin(t) / np.sqrt(3)
    return np.array([[a, -b, -b, -b], [b, a, b, -b], [b, -b, a, b], [b, b, -b, a]])


size = 0.001
for t in (0.5, 1.0, 2.0):
    print(f"matter, signs of a spin, angle {t}")
    for name, d in dirs.items():
        k = size * np.array(d) / np.linalg.norm(d)
        w = np.abs(np.angle(np.linalg.eigvals(np.diag(np.exp(-1j * corners @ k)) @ spin_mixing(t)))) - t
        print(f"  {name:6s}", " ".join(f"{x:.3f}" for x in np.sort(np.abs(w)) / size))
print("matter, plain")
for name, d in dirs.items():
    k = size * np.array(d) / np.linalg.norm(d)
    w = np.angle(np.linalg.eigvals(np.diag(np.exp(-1j * corners @ k)) @ (np.eye(4) - np.ones((4, 4)) / 2)))
    print(f"  {name:6s}", " ".join(f"{x:.3f}" for x in np.sort(np.abs(w[np.abs(w) < 0.1])) / size))


def one_kind_mixing(turn):
    """One doublet of the mixing is kept, and the other one is turned."""
    w, v = np.linalg.eig(spin_mixing(1.0))
    q = np.linalg.qr(v[:, np.angle(w) > 0])[0]
    p = q @ q.conj().T
    return p + np.exp(1j * turn) * (np.eye(4) - p)


# Two ends in one place, each with a mixing of matter. They go a + b in two ticks. The half turn about the direction
# of the wave tells a wave along it (+1) from a wave across it (-1). A half turn of a spin carrier is a unit of the
# quaternions, so for two carriers the sign is that of the product.
half = np.array([[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])
turn = np.kron(half, half)
step = np.array([a + b for a in corners for b in corners])
messages = np.array([[(x == i and y == j) - (x == j and y == i) for x in range(4) for y in range(4)] for i in range(4) for j in range(i)]).T / np.sqrt(2)
k = size * np.array([0, 0, 1])
for name, mixing, basis in (
    ("ends mix as matter, codebook only", spin_mixing(1.0), messages),
    ("ends of one kind, all pairs", one_kind_mixing(2.0), np.eye(16)),
):
    U = basis.T @ np.diag(np.exp(-1j * step @ k)) @ np.kron(mixing, mixing) @ basis
    w, v = np.linalg.eig(U)
    print(name)
    for i in np.argsort(np.angle(w)):
        x = basis @ v[:, i]
        speed = np.angle(w[i]) / size / 2
        if 0.01 < abs(speed) < 10:
            print(f"  speed {speed:.3f}  half turn {(x.conj() @ turn @ x).real:+.2f}  share with both ends to one corner {np.sum(np.abs(x[::5]) ** 2):.2f}")
