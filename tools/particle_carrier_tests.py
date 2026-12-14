"""Exact rational controls. No fitted angles, clock placement or prices."""
from fractions import Fraction as F
from itertools import permutations


def rotate(r, x):
    y = list(x)
    i, j = (k for k in range(3) if k != r)
    y[i], y[j] = (3*x[i]-4*x[j])/5, (4*x[i]+3*x[j])/5
    return tuple(y)


def ray(x):
    return tuple(a*b for a in x for b in x)


def run(order, x):
    for r in order:
        x = rotate(r, x)
    return ray(x)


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
    assert run([], x) == run([], x)
    assert run([0], x) != run([1], x)


if __name__ == "__main__":
    test_carrier()
