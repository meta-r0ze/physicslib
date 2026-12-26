#!/usr/bin/env python3
"""The least ticks in which a quark goes through its eight left packets and merges none (ParticleAction.QuarkRoutine).

A step is one hop to the right and one back, with a forward clock. The least total over all permutations is found as an assignment problem.
Links are told apart by the clock readings of their eight hops. Numerical check; no measured value. Needs numpy and scipy.
"""
import collections
import re
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment

# the roots, the Gram matrix and the clock of mass_hop_placements.py, up to the placements
exec(re.split(r"^A4=", Path(__file__).with_name("mass_hop_placements.py").read_text(), flags=re.M)[0])

# ClockSymmetry.chartMatrix: four coordinates of spacetime, time first, and four inside
CHART = np.array([[2, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 1, 0, -2], [0, 0, 0, 0, 0, 1, -2, 2], [0, 0, 0, 0, 0, -1, 2, 0],
                  [2, 0, -2, 0, 0, 1, 0, 0], [0, 0, 2, -2, 0, 1, 0, 0], [0, -2, 0, 2, -2, 1, 0, 0], [0, -2, 0, 0, 2, -1, 0, 0]])


def plus(p, q, s=1):
    return tuple(int(a + s * b) for a, b in zip(p, q))


def main():
    inside = collections.defaultdict(list)
    for r in roots:
        inside[tuple(int(v) for v in CHART @ np.array(r))[4:]].append(r)
    eight = [k for k in inside if any(k) and len(inside[k]) == 8]
    found = collections.Counter()
    for left in eight:
        for right in eight:
            hops = inside.get(plus(right, left, -1), [])
            if left == right or len(hops) != 8:
                continue
            packets, targets = inside[left], set(inside[right])
            time = np.full((8, 8), 10**6)
            held = 0
            for i, p in enumerate(packets):
                out = [r for r in hops if plus(p, r) in targets]
                held += all(ph(r) != 0 for r in out)
                for r in out:
                    for q in hops:
                        end = plus(plus(p, r), q, -1)
                        if end in packets:
                            j = packets.index(end)
                            time[i, j] = min(time[i, j], ph(r) % 43 + (-ph(q)) % 43)
            a, b = linear_sum_assignment(time)
            found[held, int(time[a, b].sum())] += 1
    for (held, total), n in sorted(found.items()):
        print(f"packets without a silent hop {held}   least ticks in all {total} = 43 * {total // 43}   links {n}")


if __name__ == "__main__":
    main()
