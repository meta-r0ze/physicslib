#!/usr/bin/env python3
"""Six quarks at one place, with exact whole numbers. Run it from the root of the repo.

Used by src/HadronTransfer (SlotOverlap, Contact, OneWhole). It prints the number of colourless states, their
spin and u/d spin, how much of two nucleons is in them, the sums of the exchanges over the 15 pairs, the
weights of the pairs with spins alike, and how much of the time a given three of the six quarks is colourless.
"""
from itertools import combinations, permutations, product
from collections import Counter,defaultdict
from fractions import Fraction
from pathlib import Path
from ast import literal_eval
from math import comb
import sympy as sp
src=Path('src/HadronTransfer/PionSpin.lean').read_text()
support=literal_eval(src.split('def support')[1].split('!')[1].split(' i\n')[0])
large=literal_eval(src.split('if j ∈ ')[2].split(' then')[0])
def clean(v):return {x:a for x,a in v.items() if a}
def put(v,x,a):
    if len(set(x))==len(x):
        v[tuple(sorted(x))]+=a*(-1)**sum(i>j for i,j in combinations(x,2))
def norm(v):return sum(a*a for a in v.values())
def N(i):
    v={tuple(4*c+(x//4**c)%4 for c in range(3)):
       (1 if i in (0,3) else -1)*(4 if x in large else -2) for x in support[i]}
    assert norm(v)==72
    return v
def fuse(pairs):
    v=Counter()
    for i,j,k in pairs:
        for a,b in product(N(i),N(j)):
            put(v,a+b,k*N(i)[a]*N(j)[b])
    return clean(v)
def act(v,fn):
    w=Counter()
    for x,a in v.items():
        for i,u in enumerate(x):
            for t,k in fn(u):
                put(w,x[:i]+(t,)+x[i+1:],a*k)
    return clean(w)
def colour(i,j):return lambda u:[(u+4*(i-j),1)] if u//4==j else []
def ladder(m,up):return lambda u:[(u^m,1)] if bool(u&m)==up else []
def weight(x,m):return 3-sum(bool(u&m) for u in x)
def sector(x):return weight(x,2),weight(x,1)
def add(v,w,k=1):
    z=Counter(v)
    for x,a in w.items():z[x]+=a*k
    return clean(z)
def scale(v,k):return clean({x:a*k for x,a in v.items()})
def cas(v,m):
    return add(act(act(v,ladder(m,True)),ladder(m,False)),
               {x:a*weight(x,m)*(weight(x,m)+1) for x,a in v.items()})
def swaps(v,mask):
    w=Counter()
    for x,a in v.items():
        for i,j in combinations(range(len(x)),2):
            y=list(x)
            d=(x[i]^x[j])&mask
            y[i]^=d;y[j]^=d
            put(w,y,a)
    return clean(w)
basis=[sum(x,()) for x in product(*(list(combinations(range(4*c,4*c+4),2)) for c in range(3)))]
ops=[colour(i,j) for i in range(3) for j in range(3) if i!=j]
def dim(b,fs):
    columns=[{(i,y):a for i,f in enumerate(fs) for y,a in act({x:1},f).items()} for x in b]
    keys=set().union(*columns)
    return len(b)-sp.SparseMatrix(len(keys),len(b),{(i,j):c[y] for i,y in enumerate(keys) for j,c in enumerate(columns) if y in c}).rank()
d=dim(basis,ops)
print('full singlet dimension',d)
for s,t in product(range(4),repeat=2):
    b=[x for x in basis if sector(x)==(s,t)]
    if b:
        n=dim(b,ops+[ladder(1,True),ladder(2,True)])
        if n:print('S,T,multiplicity',s,t,n)
for name,s,t,p in [('triplet',1,0,[(0,1,1),(1,0,-1)]),('middle',1,0,[(0,3,1),(2,1,1),(1,2,-1),(3,0,-1)]),('singlet',0,1,[(0,3,1),(2,1,-1),(1,2,1),(3,0,-1)]),('wrong symmetry',1,1,[(0,1,1),(1,0,1)])]:
    v=fuse(p)
    print(name,len(v),norm(v),'projected fraction',Fraction(norm(v),len(p)*72**2*comb(6,3)))
    assert Fraction(norm(v),len(p)*72**2*comb(6,3)) == (Fraction(1,9) if name!="wrong symmetry" else 0)
    if not v:continue
    assert all(not act(v,f) for f in ops)
    assert cas(v,2)==scale(v,s*(s+1)) and cas(v,1)==scale(v,t*(t+1))
    for mask in (12,2,1,14):
        w=swaps(v,mask)
        x=next(iter(v));a=Fraction(w.get(x,0),v[x])
        assert w==scale(v,a)
        print('swap',mask,a)

def pair_support(v,sign):
    # Annihilate two slots, then project on spin triplet and colour parity.
    rows=defaultdict(Counter)
    for x,a in v.items():
        for i,j in combinations(range(6),2):
            rest=tuple(t for n,t in enumerate(x) if n not in (i,j))
            for l,r,k in [(x[i],x[j],1),(x[j],x[i],-1)]:
                for mask,factor in [(0,1),(2,1),(12,sign),(14,sign)]:
                    d=(l^r)&mask
                    u,w=l^d,r^d
                    rows[u//4,w//4][u%4,w%4,rest]+=a*k*factor*(-1)**(i+j-1)
    for (i,j),r in rows.items():
        assert clean(r)==clean(scale(rows[j,i],sign))
    assert all(clean(rows[i,j]) for i in range(3) for j in range(i+(sign<0),3))
    # Distinct unordered pairs leave different colour counts on the other four.
    return Fraction(sum(norm(r) for r in rows.values()),32*norm(v))
def colourless_three(v):
    # Take three quarks out with the colour singlet, for each choice of their spins and labels.
    total=0
    for sf in product(range(4),repeat=3):
        w=Counter()
        for c in permutations(range(3)):
            k0=(-1)**sum(c[a]>c[b] for a,b in combinations(range(3),2))
            for x,a in v.items():
                y,k,there=list(x),k0,True
                for col,f in zip(c,sf):
                    slot=4*col+f
                    if slot not in y:
                        there=False
                        break
                    n=y.index(slot);k*=(-1)**n;y.pop(n)
                if there:w[tuple(y)]+=k*a
        total+=norm(w)
    return Fraction(total,6*120*norm(v))
for name,p in [('triplet',[(0,1,1),(1,0,-1)]),('middle',[(0,3,1),(2,1,1),(1,2,-1),(3,0,-1)]),('singlet',[(0,3,1),(2,1,-1),(1,2,1),(3,0,-1)])]:
    v=fuse(p)
    assert (pair_support(v,-1),pair_support(v,1)) == (Fraction(13,2),Fraction(5 if name=="singlet" else 7,2))
    print(name,'triplet weights, anti and symmetric',pair_support(v,-1),pair_support(v,1))
    print(name,'share of a three that is colourless',colourless_three(v))
