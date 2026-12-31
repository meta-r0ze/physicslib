#!/usr/bin/env python3
"""The price of a link with colour, from the triangles of D4 that go over a tick. First order only.

Used by src/E8Action/TODO.md (the price of a link with colour) and src/HadronAction (Orbit).

1. How often is a triangle in the sum of LatticeGibbs.action? It runs over each place and each ordered pair of roots.
2. A line of colour on silent links goes on for one tick over triangles that cross the tick. How many for each link?
3. Each triangle has the weight u, the mean of the colour of one quark at the bill B Re tr(1 - U) for one triangle.
   The rate of a link for a tick is then -(number) log u, if the weight of a tick is read as exp(-rate).
4. The price of a hop is 1/(4 sqrt 2) for a tick, if matter goes one step along an axis in a tick.

Step 3 is the first term of a series in u. It is good if u is small, and no more than a hint if u is near one.
"""
import itertools
import numpy as np

R = [v for v in itertools.product((-1, 0, 1), repeat=4) if sum(x * x for x in v) == 2]
RS = set(R)
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
add = lambda a, b: tuple(x + y for x, y in zip(a, b))


def ordered():
    """In how many (place, ordered pair) is one triangle?"""
    pairs = [(a, b) for a in R for b in R if sum(x * y for x, y in zip(a, b)) == 1]
    t = frozenset(((0,) * 4, *pairs[0]))
    return len(pairs), sum(frozenset((x, add(x, a), add(x, b))) == t for x in t for a, b in pairs)


def over_a_tick():
    """One silent link (0, r), and its two ends moved by the same forward root t: the least triangles between."""
    forward = [t for t in R if t[0] == 1]
    found = set()
    for r in (r for r in R if r[0] == 0):
        ways = 0
        for t in forward:
            # Two triangles share a diagonal, from one end now to the other end after the tick.
            ways += (sub(t, r) in RS) + (add(t, r) in RS)
        found.add(ways)
    return len(forward), found


def mean(B, n=400, colour="quark"):
    """The mean of the colour over its size, for the weight exp(B Re tr U) on SU(3), over the angles of U."""
    a = 2 * np.pi * (np.arange(n) + 0.5) / n
    x, y = np.meshgrid(a, a)
    z = [np.exp(1j * x), np.exp(1j * y), np.exp(-1j * (x + y))]
    haar = np.prod([abs(z[i] - z[j]) ** 2 for i, j in ((0, 1), (0, 2), (1, 2))], axis=0)
    one, two = sum(z), sum(x * x for x in z)
    form, size = {"quark": (one, 3), "gluon": (abs(one) ** 2 - 1, 8), "two quarks": ((one * one + two) / 2, 6)}[colour]
    w = haar * np.exp(B * (one.real - 3))
    return (w * form).sum().real / w.sum() / size


if __name__ == "__main__":
    n, six = ordered()
    print(n, "ordered pairs at a place; one triangle is in the sum", six, "times")
    f, ways = over_a_tick()
    print(f, "forward roots; ways to carry a silent link over a tick with two triangles:", sorted(ways))
    hop = 1 / (4 * np.sqrt(2))
    print("   B for one triangle      u    rate of a link for a tick   over the price of a hop")
    for B in (0.5, 1.0, 1.5, 3.0):
        u = mean(B)
        print("%14.2f %14.3f %20.2f %25.1f" % (B, u, -2 * np.log(u), -2 * np.log(u) / hop))
    print("Rates for a tick at B = 1/2 on two triangles, and over the usual factor of the colour (E8Action.TickTransfer)")
    for name, factor in (("quark", 4 / 3), ("gluon", 3), ("two quarks", 10 / 3)):
        r = -2 * np.log(mean(0.5, colour=name))
        print("%12s %8.2f %8.2f" % (name, r, r / factor))
