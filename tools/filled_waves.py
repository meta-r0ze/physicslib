#!/usr/bin/env python3
"""How much hold do the filled waves have with real links? (src/HadronAction/TurnSpeed.lean). By number, with links drawn by tools/filled_waves.cpp.

There is no line that acts at once, no length where a line is cut, and time and place are alike. A matter wave hops on all 24 roots, with an even part as
large as the odd one (tools of E8Transitions.RootHop). Its short waves are wrong (E8Action.MirrorTick.always_second), so they are lifted: the sign of
this total takes its place, and then a turn of the walls is kept exactly. The matter does not act back on the links.
The lowest waves of a small world are read. Their mean is a known number over (size of the hold times the room), one for each count of unpaired waves.
So each count gives the size for itself, and this is the check.

    python3 tools/filled_waves.py <places> <ticks> <file> [1.6]      about 45 seconds for a draw of 4 places and 8 ticks

24 draws of 4 places and 8 ticks at n = 2.25 (seed 11, 4 rounds of smoothing) gave the size times the room 14.3(2.5), 15.2(1.3) and 13.3(2.1) for
0, 1 and 2 unpaired waves. The room is 512. The root of the price of a line there is 0.75 to 0.80 for a tick (tools/link_price.cpp).
So the cube root of the size is 0.38 to 0.41 of it: 170 to 180 MeV at 440, where 291 is asked for. A link is 0.5 fm long there, which is far too coarse,
and the size is not turned into the one at 2 GeV. So this is a first number and no answer. Finer links need far longer runs.
"""
import sys
import numpy as np
g = np.zeros((4, 4, 4), complex); z = np.zeros((2, 2)); g[0] = np.block([[z, np.eye(2)], [np.eye(2), z]])
for i, s in enumerate(([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])): s = np.array(s); g[i + 1] = np.block([[z, -1j * s], [1j * s, z]])
v = (-1, 0, 1); R = [r for r in ((a, b, c, d) for a in v for b in v for c in v for d in v) if sum(x * x for x in r) == 2]
link = np.dtype([("q", "<i4", 7), ("U", "<c16", (3, 3))])  # tick, three places, root, end, start


def waves(c, V, T, rho):
    """The lowest rates on each wall, and the count of unpaired waves."""
    H = np.zeros((V, V, 12, 12), np.complex64)
    for i in np.unique(c["q"][:, 4]):
        l = c[c["q"][:, 4] == i]; r = np.array(R[i]); G = sum(r[m] * g[m] for m in range(4)); x, y = l["q"][:, 6], l["q"][:, 5]; t = l["q"][:, 0] + r[0]
        U = l["U"] * np.where((t < 0) | (t >= T), -1., 1.)[:, None, None]; even = 2**.5 * np.eye(4)
        np.add.at(H, (x, y), np.einsum("ab,xij->xaibj", (G - even) / 12, U).reshape(-1, 12, 12)); np.add.at(H, (y, x), np.einsum("ab,xji->xaibj", (-G - even) / 12, U.conj()).reshape(-1, 12, 12))
    H = H.transpose(0, 2, 1, 3).reshape(12 * V, 12 * V); H[np.diag_indices(12 * V)] += 2 * 2**.5 - rho
    wall = np.tile(np.repeat([1, 1, -1, -1], 3), V).astype(np.float32); w, u = np.linalg.eigh(wall[:, None] * H); e = (u * np.sign(w)) @ u.conj().T
    low = [np.sort(rho * np.sqrt(np.maximum(0, 2 * (1 + s * np.linalg.eigvalsh(e[wall == s][:, wall == s])))))[:8] for s in (1, -1)]
    return low, round(-np.trace(e).real / 2)


if __name__ == "__main__":
    L, T = int(sys.argv[1]), int(sys.argv[2]); V = L**3 * T // 2; rho = float(sys.argv[4]) if len(sys.argv) > 4 else 1.6; mean = {0: 1.773, 1: 3.110, 2: 4.344}; got = {}
    for c in np.fromfile(sys.argv[3], dtype=link).reshape(-1, 12 * V):
        low, count = waves(c, V, T, rho); first = max(low[0][0], low[1][0]); got.setdefault(abs(count), []).append(first); print(f"unpaired {count}: lowest paired {first:.3f}", flush=True)
    for k in sorted(got):
        if k in mean: print(f"{k} unpaired, {len(got[k])} draws: size times the room {mean[k] / np.mean(got[k]):.1f}")
