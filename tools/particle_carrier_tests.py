"""Exact rational controls. No fitted angles, clock placement or prices."""
from fractions import Fraction as F
from itertools import combinations, permutations, product


def rotate(r, x):
    y = list(x)
    i, j = (k for k in range(3) if k != r)
    y[i], y[j] = (3*x[i]-4*x[j])/5, (4*x[i]+3*x[j])/5
    return tuple(y)


def ray(x):
    return tuple(a*b for a in x for b in x)


def tuple_after(order, x):
    for r in order:
        x = rotate(r, x)
    return x


def run(order, x):
    return ray(tuple_after(order, x))


def test_carrier():
    x = tuple(map(F, (1, 2, 3)))
    for r in range(3):
        y = rotate(r, x)
        assert y[r] == x[r] and sum(t*t for t in y) == 14
        assert run([r], x) == run([r], tuple(-t for t in x))
        assert run([], x) != run([r], x)  # same input before idle vs active
        for s in range(r):
            assert run([r, s], x) != run([s, r], x)
    words = [p for p in permutations(range(3)) if p.index(2) < p.index(0)]
    assert len({run(w, x) for w in words}) == len(words) == 3
    assert {sum(a != b for a, b in zip(w, w[1:])) for w in words} == {2}
    # Equal immediate outputs are insufficient to merge cursors.
    a, b = [2, 0], [2, 1]
    assert run(a[:1], x) == run(b[:1], x)
    assert run(a, x) != run(b, x)
    for d in range(1, 43):
        assert len({k*d % 43 for k in range(43)}) == 43
    # Endpoint identity can hide two paid ray changes.
    y = rotate(2, x)
    z = ((3*y[0]+4*y[1])/5, (-4*y[0]+3*y[1])/5, y[2])
    assert ray(x) != ray(y) and z == x
    # A fixed e2 payload cannot also be the e1 axis of the next gate.
    e2 = tuple(map(F, (0, 0, 1)))
    assert rotate(2, e2) == e2 and rotate(1, e2) != e2


def test_frames_and_slots():
    # f maps physical indices to local ones. Local coordinate 0 is reserved.
    frames = {r: [f for f in permutations(range(3)) if f[r] == 0]
              for r in range(3)}

    def push(f, x):
        return tuple(x[f.index(i)] for i in range(3))

    def pull(f, x):
        return tuple(x[i] for i in f)

    x = tuple(map(F, (1, 2, 3)))
    active = sorted(set(range(43)) - {43*k//11 for k in range(11)})
    assert len(active) == 32
    for order in permutations(range(3)):
        if order.index(2) > order.index(0):
            continue
        for fs in product(*(frames[r] for r in order)):
            y = push(fs[0], x)
            for k, (r, f) in enumerate(zip(order, fs)):
                if k:
                    # Passive change of coordinates, no physical price asserted.
                    y = push(f, pull(fs[k-1], y))
                z = push(f, rotate(r, pull(f, y)))
                assert y[0] == z[0]
                y = z
            assert pull(fs[-1], y) == tuple_after(order, x)
        # One net gate per chosen opportunity. No frame-specific deadlines.
        count = 0
        for slots in combinations(active, 3):
            gates = dict(zip(slots, order))
            assert tuple_after((gates[t] for t in range(43) if t in gates), x) == tuple_after(order, x)
            count += 1
        assert count == 4960


if __name__ == "__main__":
    test_frames_and_slots()
    test_carrier()
