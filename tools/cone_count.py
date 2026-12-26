#!/usr/bin/env python3
"""Count the events in the past light cone of a point, on the places of E8 in space, against the volume of the cone.

Places: all three numbers even, or all odd. One hop has the length 2. At t ticks back the cone holds the places within t hops,
or within t / sqrt(3) hops for light on long waves (E8Transitions.LinkShift.light_pace).
Prints, for n ticks, the mean and the scatter over random centres of (count - volume), divided by n^2, and the same for a node.
The square root of the volume is 1.447 n^2 for one hop and 0.635 n^2 for light. Used in E8Transitions.CountScatter. Numerical; no measured value.
"""
import math
import random


def ball(centre, r2):
    """Places within the squared distance r2 of the centre."""
    if r2 < 0:
        return 0
    x, y, z = centre
    total = 0
    r = math.sqrt(r2)
    for par in (0, 1):
        for a in range(math.ceil((x - r - par) / 2), math.floor((x + r - par) / 2) + 1):
            q1 = r2 - (2 * a + par - x) ** 2
            if q1 < 0:
                continue
            s = math.sqrt(q1)
            for b in range(math.ceil((y - s - par) / 2), math.floor((y + s - par) / 2) + 1):
                q2 = q1 - (2 * b + par - y) ** 2
                if q2 < 0:
                    continue
                w = math.sqrt(q2)
                total += math.floor((z + w - par) / 2) - math.ceil((z - w - par) / 2) + 1
    return total


def rows(centre, ticks, node, slow):
    """(count - volume) / n^2 at each tick, for the speed squared 1 / slow, with the steady part of the midpoint rule taken off."""
    count, out = 0.0, {}
    for t in range(ticks + 1):
        r2 = (2 * t) ** 2 / slow
        # events exactly on the edge count one half; only a node has them
        count += (ball(centre, r2 + 1e-6) + ball(centre, r2 - 1e-6)) / 2 if node else ball(centre, r2)
        n = t + 0.5
        out[t] = (count - 2 * math.pi / 3 * n**4 / slow**1.5) / n**2 + math.pi / 3 / slow**1.5
    return out


def main():
    ticks, centres = 40, 40
    for name, slow in (("one hop", 1), ("light", 3)):
        random.seed(7)
        runs = [rows([2 * random.random() for _ in range(3)], ticks, False, slow) for _ in range(centres)]
        node = rows([0, 0, 0], ticks, True, slow)
        for t in (10, 20, 40):
            v = [r[t] for r in runs]
            mean = sum(v) / len(v)
            scatter = math.sqrt(sum((x - mean) ** 2 for x in v) / len(v))
            print(f"{name:7s}  n {t:3d}  mean {mean:+.3f}  scatter {scatter:.3f}  node {node[t]:+.3f}   (all over n^2)")


if __name__ == "__main__":
    main()
