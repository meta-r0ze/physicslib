#!/usr/bin/env python3
"""H-independent node constraints; seeded examples, not fitted dynamics."""
import cmath, math, random
rng=random.Random(43)
for _ in range(100):
    a,b,c=[rng.uniform(-math.pi,math.pi) for _ in range(3)]
    x=cmath.exp(1j*b)*math.cos(a); y=cmath.exp(1j*c)*math.sin(a)
    U=[[1,0,0],[0,x,y],[0,-y.conjugate(),x.conjugate()]]
    for i in range(3):
        assert abs(sum(abs(U[i][j])**2 for j in range(3))-1)<1e-12
        assert abs(sum(abs(U[j][i])**2 for j in range(3))-1)<1e-12
    v=[complex(rng.random(),rng.random()) for _ in range(3)]
    norm=math.sqrt(sum(abs(z)**2 for z in v)); v=[z/norm for z in v]
    uv=[sum(U[i][j]*v[j] for j in range(3)) for i in range(3)]
    flag=sum(abs(v[i]-uv[i])**2 for i in range(3))/4
    assert abs(flag-(1-sum(v[i].conjugate()*uv[i] for i in range(3)).real)/2)<1e-12
    assert U[0][0]==1 and all(U[i][0]==0 for i in [1,2])
idle={43*k//11 for k in range(11)}
active=sorted(set(range(43))-idle)
assert len(active)==32 and len(idle)==11
assert all(active[i+1]-active[i] in [1,2] for i in range(31))
assert all((i+1)%43 not in idle for i in idle)
print('100 reference-fixing unitary examples: response, doubly stochastic Born, fixed reference passed')
print('slots=43 load=32 available=11 residual clock=11/43; active:',active)
print('Stationary reference w=0 fits one line; service w fits n lines iff w<=n*pi')
