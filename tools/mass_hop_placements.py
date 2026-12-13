"""MassHop placement robustness (check; no data).

`ParticleConstants.MassHop` uses one certified aligned placement of the spacetime D4
(`ParticleSubstrate.ClockAlignment`). `tools/clock_slice_alignment.py` finds ten aligned
placements with clock-word readings {-1: 6, +1: 6}. This script recomputes the mass-hop
data on each: for every ordered pair of internal packets joined by a hop class, the
per-packet count of branches whose shortest forward-only round trip is >= 42 ticks,
grouped by the hop's glue key.

Result: the ten placements form two W(A4) orbits of five (W(A4) fixes the clock plane
pointwise, so it preserves every clock reading). All ten give the same data once the
three nonzero glue-key labels may permute; the labels themselves depend on which A3
path names the placement. Tiers come from the patterns, not from key labels, so the
tier ladder is placement-independent.
"""
import numpy as np, itertools, collections
G=np.array([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
cu=np.array([1,0,0,0,0,0,0,0]); cv=np.array([0,-2,-1,1,-1,0,0,0])
ip=lambda a,b:int(np.asarray(a)@G@np.asarray(b))
ph=lambda z:(lambda r: r if r<=21 else r-43)((ip(z,cu)-2*ip(z,cv))%43)
simple=[tuple(int(x) for x in np.eye(8,dtype=int)[i]) for i in range(8)]
roots=set(simple); fr=list(roots)
while fr:
    new=[]
    for r in fr:
        for s in simple:
            t=tuple(int(a-ip(r,s)*b) for a,b in zip(r,s))
            if t not in roots: roots.add(t); new.append(t)
    fr=new
roots=sorted(roots)
A4=[r for r in roots if ip(r,cu)==0 and ip(r,cv)==0]
def closure(gens):
    S=set(gens)|{tuple(-x for x in g) for g in gens}; fr=list(S)
    while fr:
        new=[]
        for r in fr:
            for g in gens:
                t=tuple(int(a-ip(r,g)*b) for a,b in zip(r,g))
                if t not in S: S.add(t); new.append(t)
        fr=new
    return S

def refl(r,x): x=np.array(x); return tuple(int(v) for v in x-ip(x,r)*np.array(r))
placements={}
for x,y,z in itertools.permutations(A4,3):
    if ip(x,y)!=-1 or ip(y,z)!=-1 or ip(x,z)!=0: continue
    D3=closure([x,y,z])
    if len(D3)!=12: continue
    for w in roots:
        if ip(w,y)!=1 or ip(w,x) or ip(w,z): continue
        D=closure([x,y,z,w])
        if len(D)!=24: continue
        if dict(collections.Counter(ph(r) for r in D if r not in D3))!={-1:6,1:6}: continue
        placements.setdefault(frozenset(D),(x,y,z,w))
orbits=[]; seen=set()
for D in placements:
    if D in seen: continue
    orb={D}; fr=[D]
    while fr:
        E=fr.pop()
        for r in A4:
            F=frozenset(refl(r,q) for q in E)
            if F not in orb: orb.add(F); fr.append(F)
    seen|=orb; orbits.append(orb)
def hop_data(P):
    x,y,z,w=P
    S=np.array(P,float); Gs=S@G@S.T
    ipt=lambda r: tuple(int(v) for v in np.round(2*(np.array(r)-np.linalg.solve(Gs,S@G@np.array(r,float))@S)))
    key=lambda r:((ip(r,x)+ip(r,z))%2,(ip(r,x)+ip(r,w))%2)
    cls=collections.defaultdict(list)
    for r in roots: cls[ipt(r)].append(r)
    pk=[v for v in cls if any(v)]
    out=collections.Counter()
    for L in pk:
        for R in pk:
            t=tuple(p-q for p,q in zip(R,L))
            if L==R or t not in cls: continue
            H=cls[t]; PR=set(cls[R]); PLs=set(cls[L]); pat=[]
            for pl in cls[L]:
                n=0
                for r1 in H:
                    Q=tuple(p+q for p,q in zip(pl,r1))
                    if Q not in PR: continue
                    best=min(ph(r1)%43+(-ph(r2))%43 for r2 in H if tuple(p-q for p,q in zip(Q,r2)) in PLs)
                    n+=best>=42
                pat.append(n)
            out[(key(H[0]),tuple(sorted(pat)))]+=1
    return out
def label_free(d):
    by=collections.defaultdict(list)
    for (k,p),n in d.items(): by[k].append((p,n))
    return tuple(sorted(tuple(sorted(v)) for v in by.values()))
data={D:hop_data(P) for D,P in placements.items()}
print('aligned placements:',len(placements),' W(A4) orbits:',[len(o) for o in orbits])
print('distinct hop data, key labels free :',len({label_free(d) for d in data.values()}))
print('distinct hop data, key labels fixed:',len({frozenset(d.items()) for d in data.values()}))
