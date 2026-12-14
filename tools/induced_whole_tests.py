#!/usr/bin/env python3
"""Finite quotient, work-account, and unitary readout countertests; no data."""
import math
X=range(4); q=lambda x:x%2
lumpable=lambda f: all(q(f(x))==q(f(y)) for x in X for y in X if q(x)==q(y))
f=lambda x:(x+2)%4
assert lumpable(f)
bad=lambda x:[0,1,1,3][x]
assert not lumpable(bad)
# Future observations give the coarsest closed refinement on this finite carrier.
def future(x):
 out=[]
 for _ in X:
  out.append(q(x)); x=bad(x)
 return tuple(out)
assert all(future(bad(x))==future(bad(y)) for x in X for y in X if future(x)==future(y))
assert future(0)!=future(2)
# Costs can vary within a coarse class, despite deterministic lumpability.
cost=lambda x:1+x
assert q(0)==q(2) and cost(0)!=cost(2)
# A reserve trace constrains intake-demand, not the paid demand separately.
assert [n*(2-1) for n in X] == [n*(9-8) for n in X]
# A non-surjective coarse map cannot determine the update outside its image.
assert all(g(0)==0 for g in [lambda x:0, lambda x:x])
# Sequential operations may move both coarse/metadata; positive work can have no state change.
q2=lambda s:s[0]; m=lambda s:s[1]
s=(0,0); ops=[lambda s:(1-s[0],1-s[1]),lambda s:(s[0],1-s[1]),lambda s:s]
c=[q2(op(s))!=q2(s) for op in ops]
assert c==[True,False,False] and m(ops[0](s))!=m(s) and ops[2](s)==s
assert sum([2,3,5][i] for i in range(3) if c[i])+sum([2,3,5][i] for i in range(3) if not c[i])==10
assert q2(ops[0](ops[0](s)))==q2(s) # paid coarse changes cancel over a tick
# Markov lumpability is equality of block-summed probabilities, a different condition.
blocks=[[0,1],[2,3]]
P=[[.5,.5,0,0],[.2,.8,0,0],[0,0,.3,.7],[0,0,.6,.4]]
assert all(abs(sum(P[x][z] for z in b)-sum(P[y][z] for z in b))<1e-12 for a in blocks for x in a for y in a for b in blocks)
P[1]=[0,0,1,0]
assert sum(P[0][z] for z in blocks[0])!=sum(P[1][z] for z in blocks[0])
# Strictly local updates: each amplitude advances without reading the other.
local=lambda s:(s[0],1j*s[1])
read=lambda s:abs(s[0]+s[1])**2/2
a=1/math.sqrt(2)
x=(a,1j*a); y=(a,-1j*a)
assert abs(read(x)-read(y))<1e-12
assert abs(read(local(x))-read(local(y)))>.9
# Reference-fixing unitary 1 direct-sum H: same Born populations, different next populations.
a=1/math.sqrt(2)
U=[[1,0,0],[0,a,a],[0,a,-a]]
plus=[0,a,a]; minus=[0,a,-a]
mv=lambda v:[sum(U[i][j]*v[j] for j in range(3)) for i in range(3)]
born=lambda v:[abs(z)**2 for z in v]
assert born(plus)==born(minus)
assert abs(born(mv(plus))[1]-born(mv(minus))[1])>.9
# NodeRecord's operator Born matrix also fails: V and ZV have equal weights,
# but the same subsequent left passage H sends them to identity versus swap.
mm=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
Z=[[1,0,0],[0,1,0],[0,0,-1]]
V=mm(Z,U)
weights=lambda A:[[abs(z)**2 for z in row] for row in A]
assert weights(U)==weights(V)
assert abs(weights(mm(U,U))[1][1]-weights(mm(U,V))[1][1])>.9
# Pure-state density retains coherence and obeys U rho U* for every vector.
for v in [plus,minus]:
 rho=[[v[i]*complex(v[j]).conjugate() for j in range(3)] for i in range(3)]
 out=[[sum(U[i][k]*rho[k][l]*complex(U[j][l]).conjugate() for k in range(3) for l in range(3)) for j in range(3)] for i in range(3)]
 w=mv(v)
 assert all(abs(out[i][j]-w[i]*complex(w[j]).conjugate())<1e-12 for i in range(3) for j in range(3))
print('PASS: deterministic/Markov lumpability; unreachable-state uniqueness; non-descending cost; mixed/inert operations; Born failure; coherent density sufficiency')
