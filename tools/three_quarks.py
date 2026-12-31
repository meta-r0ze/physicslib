#!/usr/bin/env python3
"""Three quarks that hop on the silent links, with a price for links and one for spins alike. (Codex)

Used by src/HadronAction (ReturnRate, AxialRoom). All three move, with no momentum in all. The rate of a hop is that of
E8Transitions.RootHop, upper waves only and with no turn of the spin. A link with colour costs 8/3 for a tick
(E8Action.CoupledStep, weak fluxes), and the links are the shortest that join the three. A pair with spins alike pays k if it is at one place.
The lattice has N places along each direction and closes on itself. These are the least waves that the solver finds from a start
at one place. No bound is certified.

Columns: mass, k over pi, 2 for the nucleon or 1 for the Delta, rate for a tick, weight of all at one place, mean number of links,
axial count (0 for the Delta), error of the solver. With N = 6 it takes some minutes.

Usage: python3 tools/three_quarks.py [N]
"""
import sys
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.sparse.csgraph import shortest_path
from scipy.fft import fftn, ifftn
N=int(sys.argv[1]) if len(sys.argv)>1 else 4
D=(N,)*3
V=N**3
t=1/(4*np.sqrt(2))
s=8/3
six=np.array([[1,0,0],[0,1,0],[0,0,1],[1,-1,0],[1,0,-1],[0,1,-1]])
B=np.array([[1,1,0],[1,0,1],[0,1,1]])
x=np.indices(D).reshape(3,V).T
def idx(z): return np.ravel_multi_index(tuple((z%N).T),D)
adj=np.zeros((V,V))
for d in six: adj[np.arange(V),idx(x+d)]=1
dist=shortest_path(adj,directed=False)
# Relative positions x,y,0. Exact minimum over junctions on this torus.
links=np.minimum.reduce([dist[j,:,None]+dist[j,None,:]+dist[j,0] for j in range(V)])
u=2*np.pi*x@six.T/N
p=2*np.sin(u)@(six@B)/np.sqrt(2)
# S_z=+1/2, basis indexed by location of down spin, restricted to sum zero.
C=np.array([[1,-1,0],[1,1,-2]]).T/np.sqrt([2,6])
Z=np.array([np.eye(2)-2*np.outer(r,r) for r in C])
# Triplet projector = (1+swap)/2.
for m in [0.,0.1]:
    E=t*np.sqrt((p*p).sum(1)+(m+2*(1-np.cos(u)).sum(1))**2)
    kin=E[:,None]+E[None,:]+E[idx((x[:,None]+x).reshape(-1,3)).reshape(V,V)]
    for k in [0,np.pi,3*np.pi]:
        for dim in [2,1]:
            A=np.zeros((V,V,dim,dim))
            for i,j,mask in [(0,1,np.eye(V)),(0,2,np.arange(V)[:,None]==0),(1,2,np.arange(V)[None,:]==0)]:
                P=np.eye(dim)
                if dim==2: P-=np.outer(C[i]-C[j],C[i]-C[j])/2
                A+=mask[:,:,None,None]*P
            W=s*links[:,:,None,None]*np.eye(dim)+k*A
            def H(v):
                a=v.reshape(V,V,dim,dim)
                axes=tuple(range(6))
                f=fftn(a.reshape(D+D+(dim,dim)),axes=axes)
                f*=kin.reshape(D+D+(1,1))
                return (ifftn(f,axes=axes).real.reshape(a.shape)+W@a).ravel()
            # Second index is spectator flavour. Start in joint permutation singlet.
            seed=np.zeros_like(W); seed[0,0]=np.eye(dim)
            L=seed.size
            e,v=eigsh(LinearOperator((L,L),matvec=H,dtype=float),v0=seed.ravel(),k=1,which='SA',tol=1e-10)
            v=v[:,0]; a=v.reshape(W.shape)
            prob=(a*a).sum((2,3))
            axial=sum((a*(z@a@z)).sum() for z in Z) if dim==2 else None
            print(m,round(k/np.pi),dim,*np.round([e[0],prob[0,0],(prob*links).sum(),axial or 0],7), 'res',np.linalg.norm(H(v)-e[0]*v),flush=True)
