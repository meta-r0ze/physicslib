#!/usr/bin/env python3
"""Every split of the cheapest seed into four forward ticks and two silent roots.

Uses the same E8 data as `E8Transitions.Release`. Prints, for each spatial rank of the four
ticks, how many choices there are, how many have a tree in which each split is at a right angle,
and for how many the two silent roots add up to zero. No physical data."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement as choose

EDGES = [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
SEED = (0, 1, 0, 2, 3, 0, 0, 0)
AXES = [(2, 3, 4, 6, 5, 4, 4, 2), (2, 3, 4, 6, 5, 4, 2, 2), (2, 3, 4, 6, 5, 4, 2, 0)]
CU, CV = (1, 0, 0, 0, 0, 0, 0, 0), (0, -2, -1, 1, -1, 0, 0, 0)


def pair(a, b):
    return 2 * sum(x * y for x, y in zip(a, b)) - sum(a[i] * b[j] + a[j] * b[i] for i, j in EDGES)


def add(*vs):
    return tuple(map(sum, zip(*vs)))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def roots():
    simple = [tuple(int(i == j) for j in range(8)) for i in range(8)]
    seen, new = set(simple), list(simple)
    while new:
        r = new.pop()
        for s in simple:
            k = pair(r, s)
            q = tuple(x - k * y for x, y in zip(r, s))
            if q not in seen:
                seen.add(q)
                new.append(q)
    return sorted(seen)


def rank(points):
    rows = [list(sub(p, points[0])) for p in points[1:]]
    n = 0
    for c in range(3):
        p = next((r for r in rows[n:] if r[c]), None)
        if p is None:
            continue
        i = rows.index(p, n)
        rows[n], rows[i] = rows[i], rows[n]
        rows[n + 1:] = [[x * p[c] - y * r[c] for x, y in zip(r, p)] for r in rows[n + 1:]]
        n += 1
    return n


def square(leaves):
    """Is there a binary tree with a right angle at each split?"""
    g = [[pair(a, b) for b in leaves] for a in leaves]

    @lru_cache(None)
    def ok(m):
        if m & (m - 1) == 0:
            return True
        s = (m - 1) & m
        while s:
            o = m ^ s
            if s > o and ok(s) and ok(o) and not sum(g[i][j] for i in range(6) if s >> i & 1 for j in range(6) if o >> j & 1):
                return True
            s = (s - 1) & m
        return False
    return ok(63)


def main():
    all_roots = roots()
    read = lambda z: (pair(z, CU) - 2 * pair(z, CV)) % 43
    place = lambda z: tuple(pair(z, a) for a in AXES)
    ticks, silent = ([r for r in all_roots if read(r) == k] for k in (1, 0))
    assert (len(all_roots), len(ticks), len(silent)) == (240, 22, 22)
    rests = defaultdict(list)
    for p in choose(silent, 2):
        rests[add(*p)].append(p)
    out = Counter()
    for four in choose(ticks, 4):
        d = sub(SEED, add(*four))
        for p in rests.get(d, ()):
            k = rank([place(r) for r in four])
            out[k, "all"] += 1
            out[k, "right angles"] += square(four + p)
            out[k, "rest zero"] += not any(d)
            if not any(d):
                assert len({place(r) for r in four}) == 4 and all(sum(x * x for x in place(r)) == 3 for r in four)
    for k in range(4):
        print("rank", k, {n: out[k, n] for n in ("all", "right angles", "rest zero")})


if __name__ == "__main__":
    main()
