"""Conditional lepton chart, ordered path sums and distinct-record control."""
from itertools import permutations
from sympy import Matrix, symbols, eye, expand, simplify, pi

active = (2, 1, 0)
pairs = ((0, 1), (0, 2), (1, 2))
def routes(offset):
    return ''.join("CJP"[(-active[i]-active[j]-2*offset) % 3] for i,j in pairs)

assert [routes(s) for s in range(3)] == ["CJP", "JPC", "PCJ"]
for s in range(3):
    for i,j in pairs:
        assert ((active[i]+s)-(active[j]+s)) % 3 == (active[i]-active[j]) % 3

# Independent formal stay and change factors expose every intermediate path.
A,B,H,a,b,j,u = symbols("A B H a b j u", nonzero=True)
blocks = dict(J=Matrix([[A,a,0],[-a,A,0],[0,0,1]]),
              P=Matrix([[H,0,j/u],[0,1,0],[-j*u,0,H]]),
              C=Matrix([[1,0,0],[0,B,b],[0,-b,B]]))
bare = []
for word in permutations("JPC"):
    V = eye(3)
    for step in word:
        V = blocks[step]*V
    entry = expand(V[0,2])
    if simplify(entry-j/u) == 0:
        bare.append(''.join(word))
    if ''.join(word) == "CJP":
        assert expand(entry-(H*a*b+B*j/u)) == 0
    print(''.join(word), entry)
assert bare == ["JPC"]

# A real overlap w scales the first-column interference.
solar, atm, reactor, w = symbols("solar atm reactor w", real=True)
n = (solar-(1-solar)*reactor)*(2*atm-1)
mu = solar*(1-atm)+(1-solar)*atm*reactor+w*n/2
tau = solar*atm+(1-solar)*(1-atm)*reactor-w*n/2
assert expand(mu-tau-(w-1)*n) == 0
mu2 = (1-solar)*(1-atm)+solar*atm*reactor-n/2
tau2 = (1-solar)*atm+solar*(1-atm)*reactor+n/2
assert expand(mu2-tau2+(1-reactor)*(2*atm-1)) == 0
# Z > 10 gives reactor < 3/10 < solar.
assert pi/10 > 3/10
assert 2*((1+pi/21)/2)-1 > 0
