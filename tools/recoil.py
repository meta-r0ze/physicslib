#!/usr/bin/env python3
"""Where does the first wave of light open for one free charge, with its recoil?

Used by `src/E8Transitions/Following.lean`. By number, not a proof.

The charge has the band `E(p)` of the step on the six kinds of hop, with the mass `m`, from rest up.
Light has the lowest branch of the six links on the lattice, with the price that gives long light the
speed of long matter without mass. A channel is open if `E(p-k) + w(k) = E(p)` has a solution. At `k = 0`
the two sides are equal, so a channel opens where the left side first falls below the right side.

For eight directions and four masses this prints, in units of the root of the mass:
  * the momentum where the first wave of light opens;
  * the momentum where the charge gets as fast as long light.
The grid of `k` has 24 steps on each axis and a finer set of long waves near the direction of the charge.
"""
import numpy as np

SIX = np.array([(0,1,1),(1,0,1),(1,1,0),(0,1,-1),(1,0,-1),(1,-1,0)], float)
TOP = 4*np.sqrt(2)            # speed of long light


def charge(p, m):
    x = p @ SIX.T
    v = np.sqrt(2)*(np.sin(x) @ SIX)
    return np.sqrt((v**2).sum(-1) + (m + 2*(1-np.cos(x)).sum(-1))**2)


def light(k):
    c = np.cos(k)
    s = (c*np.roll(c, 1, -1)).sum(-1)
    return 8*np.sqrt(np.clip(4 - 2*np.sqrt(np.clip(1+s, 0, None)), 0, None))


def speed(p, m, h=1e-5):
    return np.linalg.norm([(charge(p+h*e, m)-charge(p-h*e, m))/(2*h) for e in np.eye(3)])


def main():
    rng = np.random.default_rng(1)
    unit = lambda z: z/np.linalg.norm(z, axis=-1, keepdims=True)
    g = (np.arange(24)+.5)/24*2*np.pi - np.pi
    grid = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)
    ways = np.vstack([unit(np.array([(1,0,0),(1,1,0),(1,1,1)], float)), unit(rng.normal(size=(5, 3)))])
    print("mass     first light opens at      as fast as long light at    (momentum / root of the mass)")
    for m in (1e-3, 1e-2, .1, 1.):
        first, fast = [], []
        for u in ways:
            near = np.vstack([s*np.vstack([u, unit(u+.5*rng.normal(size=(30, 3)))])
                              for s in np.geomspace(.02, 2.2, 25)])
            ps = np.geomspace(1e-3*np.sqrt(m), 3., 160)

            def is_open(p):
                k = np.vstack([grid, near*p])
                return (charge(p*u-k, m) + light(k) - charge(p*u, m)).min() < -1e-13
            first.append(next((p for p in ps if is_open(p)), np.nan)/np.sqrt(m))
            fast.append(next((p for p in ps if speed(p*u, m) > TOP), np.nan)/np.sqrt(m))
        print(f"{m:<8} {np.nanmin(first):.3f} to {np.nanmax(first):.3f}"
              f"            {np.nanmin(fast):.3f} to {np.nanmax(fast):.3f}"
              f"       none in {int(np.isnan(first).sum())} / {int(np.isnan(fast).sum())} directions")


if __name__ == "__main__":
    main()
