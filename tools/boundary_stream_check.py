"""Cheap test for BoundaryHolonomyOwnsPath (ParticleConstants TODO, lepton rows).

The one-marker wall walk (ParticleSubstrate.WallRestPhase: ports = site x direction, coin flips the
direction at the marker, then stream) is simulated directly. Questions:

1. Does one refresh (43 ticks) reverse every port's direction (orientation)?  -> yes, 86/86
2. Does the fundamental mode sit equally on both direction streams?            -> yes, 0.5/0.5
3. Candidate B (one mode turning 2pi per refresh, second harmonic): sign after
   one refresh?                                                                -> +1, not a spinor
4. Candidates C and D change the muon row by pi (C bills pi per refresh, D bills
   pi + 2pi): relative size against the row                                     -> 1.5%

Readings of the boundary's 2pi per refresh:
A two direction streams, pi each (orientation reversals)   survives
B one mode at 2pi per refresh                              fails the spinor sign
C chi turns per closure (pi per refresh on average)        row off by pi
D P1 and boundary billed separately (3pi)                  row off by pi
E two hemispheres, pi each                                 same count as A
"""
import numpy as np, math
N = 43

def step(p):
    x, d = p
    if x == 0:
        d = not d
    x = (x - 1) % N if d else (x + 1) % N
    return (x, d)

ports = [(x, d) for d in (False, True) for x in range(N)]
idx = {p: i for i, p in enumerate(ports)}

flip = 0
for p in ports:
    q = p
    for _ in range(N):
        q = step(q)
    flip += q[1] != p[1]
print("ports whose direction is reversed after one refresh:", flip, "/", len(ports))

W = np.zeros((2 * N, 2 * N), complex)
for p in ports:
    W[idx[step(p)], idx[p]] = 1
ev, V = np.linalg.eig(W)
ph = np.angle(ev)
j = np.argmin(abs(ph - math.pi / N))
v = V[:, j]
f = np.sum(abs(v[:N]) ** 2) / np.sum(abs(v) ** 2)
print(f"fundamental mode: phase/tick {ph[j]:.5f}, refresh factor {np.round(ev[j]**N, 6)}, forward weight {f:.3f}")
j = np.argmin(abs(ph - 2 * math.pi / N))
print(f"candidate B: phase/tick {ph[j]:.5f}, refresh factor {np.round(ev[j]**N, 6)}")
print(f"candidates C, D: shift pi relative to the muon row 206.768: {math.pi/206.768:.4f}")
