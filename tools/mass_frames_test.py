"""Exact control using the certified MassHop pattern lists, then comparison only."""
from itertools import product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
HOPS = (ROOT / "src/ParticleConstants/MassHop.lean").read_text()
G = range(3)


def frame(sector):
    proof = HOPS.split("theorem " + sector + "_pattern :", 1)[1].split(":= by", 1)[0]
    rows = re.findall(r"longPattern (\d).*?\.Perm \[([0-9, ]+)\]", proof)
    counts = {int(i): sum(map(int, row.split(","))) for i, row in rows}
    assert len(set(counts.values())) == 3
    order = sorted(G, key=counts.get)
    print(sector, [counts[i] for i in G], order)
    return [[int(i == g) for g in order] for i in G]


def overlap(u, d):
    return [[sum(u[g][i]*d[g][j] for g in G) for j in G] for i in G]


def check():
    down = frame("down")
    up = frame("up")
    identity = [[int(i == j) for j in G] for i in G]
    v = overlap(up, down)
    assert v == identity
    print("CKM", v)
    # Gaussian integers, arbitrary phase and magnitude control for the cyclic link.
    w = [1j, 2, 3-4j]
    m = [[w[g] if h == (g+1)%3 else 0 for h in G] for g in G]
    gram = [[sum(x*y.conjugate() for x,y in zip(r,s)) for s in m] for r in m]
    assert gram == [[1,0,0],[0,4,0],[0,0,25]]
    # All signed unit/zero row pairs. Shared support can cancel.
    rows = list(product((0, 1, -1), repeat=3))
    cancelled = 0
    for a, b in product(rows, repeat=2):
        terms = [x*y for x, y in zip(a, b)]
        if sum(terms):
            assert any(x and y for x, y in zip(a, b))
        elif any(terms):
            cancelled += 1
    assert cancelled > 0
    print("shared support with cancellation", cancelled, "of", len(rows)**2)
    charged = frame("lepton")
    for neutral in (identity, charged):
        u = overlap(charged, neutral)
        assert overlap(u, u) == identity
        assert all(sum(abs(x)**2 for x in row) == 1 for row in u)
    assert overlap(charged, identity) != overlap(charged, charged)
    print("zero neutral block permits both frames, common ordered extension gives I")
    return v


def compare(v):
    tables = ROOT / "tools/e8p/E8PConstants"
    catalog = (tables / "Catalog.lean").read_text()
    data = (tables / "Experimental.lean").read_text()
    j = (v[0][0]*v[1][1]*(v[0][1]*v[1][0]).conjugate()).imag
    # c13 = 1 here. Lepton zeros apply only to a common-order resolved extension.
    for key, value in zip(("cabibbo","ckmS13","ckmS23","jarlskog",
                           "sin2Theta12","sin2Theta13","sin2Theta23"),
                          (v[0][1],v[0][2],v[1][2],j,0,0,0)):
        interval = re.search(r"\." + key + r" => \(([\d.]+), ([\d.]+)\)", catalog).groups()
        samples = data.split("." + key + " => [", 1)[1].split("]", 1)[0]
        points = re.findall(r"⟨([\d.]+),", samples)
        assert points and value < float(interval[0]) and all(value < float(x) for x in points)
        print(key, value, "Flavor", interval, "experimental central values", points)


if __name__ == "__main__":
    compare(check())
