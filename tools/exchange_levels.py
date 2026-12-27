"""Two messages of the least cost that share one sum, and the exchanges between them.

E8Transitions.Exchange: p and q both meet a third step r, and the sum p + q is kept.
The table has one entry for each r (r and -r are one reflection) that takes one ordered pair to another.
Its levels are whole numbers. In a coherent rule they are phases per tick in units of one angle.
All r in one table: that they count alike is a premise if they are not one orbit (for the sum zero they are two).
"""
import numpy as np

G = 2 * np.eye(8, dtype=int)
for a, b in [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]:
    G[a, b] = G[b, a] = -1
todo = [tuple(int(x) for x in row) for row in np.eye(8, dtype=int)]
roots = set(todo)
while todo:
    x = np.array(todo.pop())
    for i in range(8):
        y = x.copy()
        y[i] -= x @ G[i]
        y = tuple(int(t) for t in y)
        if y not in roots:
            roots.add(y)
            todo.append(y)
roots = sorted(roots)
A = np.array(roots)
P = A @ G @ A.T
index = {r: i for i, r in enumerate(roots)}
first = next(i for i in range(240) if roots[i] == (1, 0, 0, 0, 0, 0, 0, 0))
for overlap in (1, 0, -1, -2):
    other = next(j for j in range(240) if P[first, j] == overlap)
    total = A[first] + A[other]
    pairs = [k for k in range(240) if tuple(int(t) for t in total - A[k]) in index]
    place = {k: n for n, k in enumerate(pairs)}
    table = np.zeros((len(pairs), len(pairs)))
    for k in pairs:
        for r in range(240):
            if A[r] @ G @ total == 0 and P[k, r]:
                table[place[k], place[index[tuple(int(t) for t in A[k] - P[k, r] * A[r])]]] += 0.5
    levels, count = np.unique(np.linalg.eigvalsh(table).round(6), return_counts=True)
    print("overlap", overlap, "ordered pairs", len(pairs), "levels", [(int(round(v)), int(c)) for v, c in zip(levels, count)][::-1])
