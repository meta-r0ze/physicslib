#!/usr/bin/env python3
"""Area law at beta = 1/2 on the D4 triangle lattice: can a surface-counting bound reach it?
(PMAction TODO, Gauge layer.) numpy-free.

A Wilson loop's strong-coupling bound sums spanning surfaces with weight u per triangle
(u = 0.093: fundamental character coefficient of exp(beta Re tr U), SU(3), beta = 1/2). The sum
converges when u * mu < 1, mu the growth rate of triangle surfaces. This counts connected,
surface-like triangle sets (each link in at most two triangles) rooted at one triangle.

Result: counts 1, 21, 423, 8524, 174510; ratios about 20, so mu ~ 20 and u * mu ~ 1.9 > 1. The
plain surface-counting bound misses by about a factor 2 (it would need beta below about 0.27).
The leading closed surfaces are small (tetrahedra: 3 per triangle, weight 9 u^4 ~ 7e-4), so the
expansion itself is not near its edge; a proof needs a sharper method than counting.
"""
import itertools
R=[]
for i,j in itertools.combinations(range(4),2):
    for a in (1,-1):
        for b in (1,-1):
            v=[0]*4; v[i]=a; v[j]=b; R.append(tuple(v))
Rs=set(R)
add=lambda x,y: tuple(a+b for a,b in zip(x,y))
sub=lambda x,y: tuple(a-b for a,b in zip(x,y))
def tris_on_edge(p,q):
    out=[]
    for r in R:
        s=add(p,r)
        if s!=q and sub(q,s) in Rs: out.append(frozenset((p,q,s)))
    return out
def edges(t):
    t=list(t); return [frozenset(e) for e in itertools.combinations(t,2)]
O=(0,0,0,0); t0=frozenset((O,R[0],[p for p in R if sub(p,R[0]) in Rs][0]))
def grow(N,surface):
    level={frozenset([t0])}; counts=[1]
    for n in range(2,N+1):
        new=set()
        for A in level:
            ecount={}
            for t in A:
                for e in edges(t): ecount[e]=ecount.get(e,0)+1
            for e,c in ecount.items():
                if surface and c>=2: continue
                p,q=tuple(e)
                for t in tris_on_edge(p,q):
                    if t in A: continue
                    if surface and any(ecount.get(f,0)>=2 for f in edges(t)): continue
                    new.add(A|{t})
        level=new; counts.append(len(level))
        print(n,len(level),len(level)/counts[-2],flush=True)
    return counts
print("surface-like (each link in <=2 triangles), rooted at a triangle:")
grow(5,True)
