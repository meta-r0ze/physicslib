#!/usr/bin/env python3
"""The least ticks for the parts of a hadron on one clock (HadronAction.JointRoutine).

A joint step takes the time of its slowest part and keeps the total of the whole. No two joint states are merged.
Printed: all states, and the states with the smallest total. An antiquark runs the steps of its quark back.
Numerical check; no measured value. Needs numpy and scipy.
"""
import collections
import re
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment

exec(re.split(r"^def main", Path(__file__).with_name("quark_routines.py").read_text(), flags=re.M)[0])

# clock readings of the eight hops of the link, and the packets without a silent hop: this picks the quark
LINKS = {"u": (((-1, 4), (0, 4)), 1), "d": (((0, 4), (1, 4)), 1), "s": (((0, 1), (1, 6), (2, 1)), 4)}


def at(r):
    return tuple(int(v) for v in CHART @ np.array(r))


def quarks():
    inside = collections.defaultdict(list)
    for r in roots:
        inside[at(r)[4:]].append(r)
    eight = [k for k in inside if any(k) and len(inside[k]) == 8]
    found = {}
    for left in eight:
        for right in eight:
            hops = inside.get(plus(right, left, -1), [])
            if left == right or len(hops) != 8:
                continue
            packets, targets = inside[left], set(inside[right])
            time = np.full((8, 8), 10**6)
            for i, p in enumerate(packets):
                for r in hops:
                    if plus(p, r) not in targets:
                        continue
                    for q in hops:
                        end = plus(plus(p, r), q, -1)
                        if end in packets:
                            j = packets.index(end)
                            time[i, j] = min(time[i, j], ph(r) % 43 + (-ph(q)) % 43)
            key = tuple(sorted(collections.Counter(ph(h) for h in hops).items())), int((np.diag(time) > 0).sum())
            for name, want in LINKS.items():
                if key == want:
                    found.setdefault(name, (np.array([at(p)[:4] for p in packets]), time))
    for name in list(found):
        states, time = found[name]
        found[name + "~"] = -states, time.T
    return found


def main():
    part = quarks()
    for name, parts in [("pi+", "u d~"), ("pi0", "u u~"), ("K+", "u s~"), ("K0", "d s~"), ("p", "u u d"), ("n", "u d d"), ("Lambda", "u d s")]:
        total, time = np.zeros((1, 4), int), np.zeros((1, 1), int)
        for q in parts.split():
            s, t = part[q]
            n = 8 * len(total)
            total = (total[:, None] + s[None]).reshape(-1, 4)
            time = np.maximum(time[:, None, :, None], t[None, :, None, :]).reshape(n, n)
        sectors = collections.defaultdict(list)
        for i, x in enumerate(total.tolist()):
            sectors[tuple(x)].append(i)
        size = {x: sum(v * v for v in x) for x in sectors}
        small, everything, lines = min(size.values()), 0, collections.Counter()
        for x, states in sectors.items():
            t = time[np.ix_(states, states)]
            a, b = linear_sum_assignment(t)
            ticks = int(t[a, b].sum())
            everything += ticks
            if size[x] == small:
                lines[x[0], len(states), int((np.diag(t) == 0).sum()), ticks] += 1
        print(f"{name:7} states {len(total):4}   least ticks in all {everything:6}   smallest total: square {small}")
        for (time_part, states, free, ticks), n in sorted(lines.items()):
            print(f"          {n} totals with time part {time_part:2}: states {states:3}, free to stay {free:3}, least ticks {ticks}")


if __name__ == "__main__":
    main()
