"""Numerical look, not a proof: do the messages of E8Transitions.LinkMessage give light?

States: six directions r (the axes of space) and two signed polarizations at a right angle to each: 12.
One tick: mix at the site, then go one step along r. The mixing keeps the two vector sums
  E = sum of p f,   B = sum of (r x p) f
and turns the rest by a phase. In the limit of long waves the speed
does not depend on this phase; before the limit the two waves differ a little unless the phase is pi. No number is fitted. Prints the speed, in steps for each tick, of all
waves that are slow at long wavelength, for some directions of the wave."""
import numpy as np

e = np.eye(3)
states = [(s * e[i], e[j]) for i in range(3) for s in (1, -1) for j in range(3) if j != i]
rows = np.array([np.concatenate([p, np.cross(r, p)]) for r, p in states]).T
q = np.linalg.qr(rows.T)[0]
assert np.linalg.matrix_rank(rows) == 6
P = q @ q.T
rng = np.random.default_rng(1)
dirs = {"axis": [1, 0, 0], "face": [1, 1, 0], "body": [1, 1, 1], "random": rng.normal(size=3), "random 2": rng.normal(size=3)}
for phase, size in ((np.pi, 0.01), (2.0, 0.01), (1.0, 0.01), (np.pi, 0.3), (np.pi, 1.0)):
    C = P + np.exp(1j * phase) * (np.eye(12) - P)
    print(f"phase of the rest {phase:.2f}, wave number {size}")
    for name, d in dirs.items():
        k = size * np.array(d) / np.linalg.norm(d)
        U = np.diag([np.exp(-1j * r @ k) for r, _ in states]) @ C
        w = np.angle(np.linalg.eigvals(U))
        slow = np.sort(np.abs(w))[:6]
        print(f"  {name:9s}", np.round(slow / size, 4))
