#!/usr/bin/env python3
"""Seeded structural checks; no data or fitted parameters."""
import random, cmath, math, itertools
rng=random.Random(43)
def mv(A,u): return [sum(a*x for a,x in zip(row,u)) for row in A]
def close(a,b): return max(abs(x-y) for x,y in zip(a,b))<1e-10
for r in range(3):
    rest=[i for i in range(3) if i!=r]
    for _ in range(30):
        t,p,q=[rng.uniform(-3,3) for _ in range(3)]
        a=cmath.exp(1j*p)*math.cos(t); b=cmath.exp(1j*q)*math.sin(t)
        U=[[0j]*3 for _ in range(3)]; U[r][r]=1
        z=cmath.exp(1j*rng.uniform(-3,3))
        B=[[z*a,z*b],[-z*b.conjugate(),z*a.conjugate()]]
        for i,j in itertools.product(range(2),repeat=2): U[rest[i]][rest[j]]=B[i][j]
        assert close(mv(U,[int(i==r) for i in range(3)]),[int(i==r) for i in range(3)])
        assert all(U[r][j]==U[j][r]==int(j==r) for j in range(3))
        for phase in [1,-1,1j]:
            v=[phase*int(i==r) for i in range(3)]
            assert close(mv(U,v),v)
for support in [{0},{0,1}]:
    for _ in range(30):
        X=[[complex(rng.random(),rng.random()) if i!=j else 0j for j in range(3)] for i in range(3)]
        for i,j in itertools.product(range(3),repeat=2):
            if i in support or j in support: X[i][j]=0
        u=[complex(rng.random(),rng.random()) if i in support else 0j for i in range(3)]
        assert all(close(mv(X,[z*x for z,x in zip(sign,u)]),[0]*3) for sign in itertools.product([1,-1],repeat=3))
        c=next(iter(support)); b=(c+1)%3; X[b][c]=1
        assert not all(close(mv(X,[z*x for z,x in zip(sign,u)]),[0]*3) for sign in itertools.product([1,-1],repeat=3))
for _ in range(30):
    t=rng.random(); c,s=math.cos(t),math.sin(t); z=cmath.exp(1j*rng.random())
    factors=[([[1,0,0],[0,c,s],[0,-s,c]],0),([[c,0,s*z.conjugate()],[0,1,0],[-s*z,0,c]],1),([[c,s,0],[-s,c,0],[0,0,1]],2)]
    for U,r in factors: assert close(mv(U,[int(i==r) for i in range(3)]),[int(i==r) for i in range(3)])
# A finite rotation's diagonal entries need not be phases. An off-diagonal X cannot fix that.
assert abs(math.cos(0.7)) < 1
# Robustness alone does not select support: X=0 admits every u. Nor does it normalize u.
assert close(mv([[0]*3 for _ in range(3)],[1,1,1]),[0]*3)
print('PASS: reference block; independent-phase robustness; CKM references 0,1,2; premise counterexamples')
