"""Integer interval certificate for a full tick of LightMatter.generator.

m=r=1, q=n=l=0, cos(k/2)=255/256 (MovingLight.resonance).
Divide sectors by 1,g,g,g². In this basis absorption has unit coupling
and reverse edges carry g². Compute <upper|exp(-iG)|lower>/g² for
0<|g|<=1/1000. The tail bound uses the scaled row norm, uniformly in g.
No numerical libraries or floating point enter the certificate.
"""
from math import factorial, isqrt

S = 10**45
Z = (0, 0)
ONE = (S, S)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[1], -a[0]


def div(a, n):
    return a[0]//n, -((-a[1])//n)


def mul(a, b):
    p = [x*y for x in a for y in b]
    return div((min(p), max(p)), S)


def root(n):
    v = isqrt(n*S*S)
    return v, v+1


def integer(n):
    return n*S, n*S


def certificate():
    # SilentPair.axis_H and transverse, in ConcreteFermion's basis.
    A = div(mul(integer(511), root(2)), 128)
    p = div(mul(integer(255), root(1022)), 8192)
    b = add(ONE, div(integer(511), 4096))
    back = (0, div(ONE, 10**6)[1])
    rows = [[] for _ in range(16)]

    def edge(i, j, a, imag=False):
        rows[i].append((j, a, imag))

    for s, r in enumerate([2, 1, 1, 0]):
        for i in range(4):
            j = 4*s+i
            edge(j, j, integer(r))
            edge(j, j ^ 2, b if r == 1 else ONE)
            if r == 1:
                edge(j, j ^ 1, p if (s == 1) == (i < 2) else neg(p))

    for src, dst, y in [(0, 1, True), (0, 2, False), (1, 3, False), (2, 3, True)]:
        for i in range(4):
            # -A alpha_y is imaginary. -A alpha_z is real.
            a = (A if i in (0, 3) else neg(A)) if y else (A if i in (1, 2) else neg(A))
            edge(4*dst+i, 4*src+(i ^ int(y)), a, y)
            edge(4*src+i, 4*dst+(i ^ int(y)), mul(back, a), y)

    assert all(sum(max(map(abs, a)) for _, a, _ in row) <= 16*S for row in rows)
    # Input (1,0,-1,0), project onto (1,0,1,0), normalization 1/2.
    term = [(Z, Z)]*16
    term[0], term[2] = (ONE, Z), (neg(ONE), Z)
    result = [Z, Z]
    order = 90
    for n in range(1, order+1):
        nxt = []
        for row in rows:
            x = y = Z
            for j, a, imag in row:
                u, v = term[j]
                if not imag:
                    u, v = v, neg(u)
                x, y = add(x, mul(a, u)), add(y, mul(a, v))
            nxt.append((div(x, n), div(y, n)))
        term = nxt
        for i in range(2):
            result[i] = add(result[i], div(add(term[12][i], term[14][i]), 2))
    # Subsequent ratio <= 16/92 < 1/2. Projection has norm 1 in max norm.
    tail = 1 + 2*S*16**(order+1)//factorial(order+1)
    assert tail*10**25 < S
    bounds = [add(a, (-tail, tail)) for a in result]
    print('Real and imaginary enclosures in millionths:', [div(a, S//10**6) for a in bounds])
    assert any(a > S or b < -S for a, b in bounds)


if __name__ == '__main__':
    certificate()
