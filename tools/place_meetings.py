"""Numerical look, not a proof: the meetings of messages in one place (E8Transitions.PlaceRule).

24 messages: a direction r along an axis and a link m across it. Two of them meet. The place keeps the sum of m and the sum
of r x m. The script lists the meetings with more than one outcome, counts the numbers that the meetings keep, and gives the speeds
of long waves of the numbers that change sign with the end of a link. One mixing takes two ticks and a message goes
one hop in it. The speed does not depend on how often a meeting turns, only on whether it can."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product

import numpy as np

corners = [np.array(c) for c in product((1, -1), repeat=3)]
words = [(a, b) for a in corners for b in corners if np.prod(a) == np.prod(b) and (a != b).any()]
r = np.array([(a + b) / 2 for a, b in words])
m = np.array([(a - b) / 2 for a, b in words])
keys = np.hstack([m, np.cross(r, m)])
n = len(words)
assert n == 24
other_end = [next(j for j in range(n) if (r[i] == r[j]).all() and (m[i] == -m[j]).all()) for i in range(n)]
signed = (np.eye(n) - np.eye(n)[other_end]) / 2


def kept(meetings):
    rows = [np.bincount(o, minlength=n) - np.bincount(g[0], minlength=n) for g in meetings for o in g[1:]]
    if not rows:
        return np.eye(n)
    rows = np.array(rows, float)
    w, v = np.linalg.eigh(rows.T @ rows)
    return v[:, w < 1e-9]


groups = defaultdict(list)
for i, j in combinations_with_replacement(range(n), 2):
    groups[tuple(keys[i] + keys[j])].append((i, j))
two = [g for g in groups.values() if len(g) == 2]
head_on = [g for g in two if r[g[0][0]] @ r[g[0][1]] == -1]
crossing = [g for g in two if r[g[0][0]] @ r[g[0][1]] == 0]
assert len(head_on) + len(crossing) == len(two)
print("meetings with two outcomes: head-on", len(head_on), "crossing", len(crossing))
print("pairs equal to nothing:", max(len(g) for g in groups.values()))
for name, meetings in (("nothing turns", []), ("head-on turn", head_on), ("crossings turn", crossing), ("both turn", two)):
    K = kept(meetings)
    u, s, _ = np.linalg.svd(signed @ K, full_matrices=False)
    W = u[:, s > 1e-6]
    print(f"{name}: kept numbers {K.shape[1]}, signed {W.shape[1]}, speeds in hops for each tick")
    for d in ([1, 0, 0], [1, 1, 0], [1, 1, 1], [0.3, -1.2, 0.7]):
        k = np.array(d) / np.linalg.norm(d)
        speeds = np.abs(np.linalg.eigvalsh(W.T @ np.diag(r @ k / 2) @ W)).round(3)
        print("  ", d, sorted(set(speeds.tolist())))


# How full (E8Transitions.PlaceRoom). A message uses the line a forward and the line of b, each line once. So a place holds eight.
index = {(tuple(a), tuple(b)): i for i, (a, b) in enumerate(words)}


def arrangements(hand):
    c = [tuple(x) for x in corners if np.prod(x) == hand]
    return [
        [index[c[i], c[j]] for i, j in zip(first, second)]
        for k in range(5)
        for first in combinations(range(4), k)
        for second in permutations(range(4), k)
        if all(i != j for i, j in zip(first, second))
    ]


by_number = defaultdict(lambda: defaultdict(list))
for x in arrangements(1):
    for y in arrangements(-1):
        s = x + y
        by_number[len(s)][tuple(keys[s].sum(axis=0))].append(s)
print("messages in the place, arrangements, share with a choice, signed numbers kept")
for number, table in sorted(by_number.items()):
    total = sum(map(len, table.values()))
    choice = sum(len(g) for g in table.values() if len(g) > 1)
    s = np.linalg.matrix_rank(signed @ kept(list(table.values())), tol=1e-6)
    print("  ", number, total, round(choice / total, 3), s)
