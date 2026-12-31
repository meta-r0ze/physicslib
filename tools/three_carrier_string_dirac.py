#!/usr/bin/env python3
"""Three Dirac carriers with the colour string between them, in the 3^3 cube (comparison tool).

The Dirac version of tools/three_carrier_string.py. Each carrier is the confined Wilson-Dirac
carrier (tools/confined_walk.py, hard wall), kept in its 108 positive-energy modes (no pair
creation); the string is sigma_link * L_Y with L_Y the least junction length
(E8Action.SingletJunction: sum over axes of max - min), spin independent. Exact ground state in the
108^3 product space by restarted Lanczos (about 3 minutes per sigma_link, numpy only).

Result (lattice units 1/a):
  sigma_link  E_total  same-site  <1/r>   one-body rms
  0           2.524    0.0386     0.654   1.354      (free: 3 E0)
  0.15        3.079    0.0481     0.690   1.333
  0.5         4.243    0.0819     0.788   1.293
  2.67        7.683    0.699      1.592   1.571      (derived g^2 = 4)
At the derived strength the carriers cluster (<delta> 28x and <1/r> 2.8x at fixed one-body size),
but the energy rises by 5.2/a, about 1.5 GeV. The nucleon's mass and radius allow almost none of
that: the free carriers already give the binding (3E0 = 720 MeV against M_N - 3 lines = 732 MeV at
a = 0.692 fm from r_p), so the interior string is at most about 0.05/a, where <delta> gains under
10%. So the mass and the radius together keep the bag reading (free inside, the field at the wall),
and the colour string between the carriers does not supply the pair density N-Delta needs.

The 2.67 is g^2 C_F / 2 at g^2 = 4, from the formula for squares on a cube. The triangles of D4 do not have it:
g^2 is 2 or 1/3 there, by how often a triangle is read (src/E8Action/GaugePriceScale.lean).

Usage: python3 tools/three_carrier_string_dirac.py [sigma_link]
"""
import numpy as np, itertools, time, sys
src=open("tools/confined_walk.py").read().split('for n in (3,5):')[0]
exec(src)
n=3;Ns=[]
for j in range(3):
  M,sites=Nw(n,j,'0'); Ns.append(M)
V=27;H=np.kron(np.eye(V),H0)-sum(Ns)
w,U=np.linalg.eigh(H); pos=w>1e-7; Up=U[:,pos]; ep=w[pos]; K=Up.shape[1]
print('positive modes',K,'E0',ep.min())
X=np.array(sites,float)
P=X[np.array(list(itertools.product(range(V),repeat=3)))]
LY=(P.max(1)-P.min(1)).sum(1).reshape(V,V,V)
sig=float(sys.argv[1]) if len(sys.argv)>1 else 2.67
S=Up.reshape(V,8,K)      # site, comp, mode
Sm=Up            # (216,K): row index site*8+comp
Sc=Up.conj()
L216=np.repeat(np.repeat(np.repeat(LY,8,0),8,1),8,2)*sig   # (216,216,216)
def tr(c,M):      # apply M on every index of a 3-tensor
  for _ in range(3):
    c=np.tensordot(M,c,axes=([1],[0]))   # new index first
    c=np.moveaxis(c,0,2)                 # rotate so next index is first... (cyclic)
    c=np.moveaxis(c,0,2) if False else c
  return c
def Vapply(c):
  a=np.tensordot(Sm,c,axes=([1],[0]))            # X a b... -> (216,K,K)
  a=np.tensordot(a,Sm,axes=([1],[1]))            # (216,K,216)  [x,c,y]
  a=np.tensordot(a,Sm,axes=([1],[1]))            # (216,216,216) [x,y,z]
  a=a*L216
  a=np.tensordot(a,Sc,axes=([2],[0]))            # [x,y,c]
  a=np.tensordot(a,Sc,axes=([1],[0]))            # [x,c,b]
  a=np.tensordot(Sc,a,axes=([0],[0]))            # [a,c,b]
  return np.transpose(a,(0,2,1))
E3=ep[:,None,None]+ep[None,:,None]+ep[None,None,:]
def Hv(c): return E3*c+Vapply(c)
rng=np.random.default_rng(0)
v=rng.normal(size=(K,K,K))+0j
# start near free ground: weight low modes
v*=np.exp(-2*(E3-E3.min())); v/=np.linalg.norm(v)
t0=time.time()
for rest in range(3):
  Q=[v];al=[];be=[];wv=Hv(v)
  for j in range(40):
    a=np.vdot(Q[-1],wv).real; al.append(a); wv=wv-a*Q[-1]-(be[-1]*Q[-2] if be else 0)
    for q in Q: wv-=np.vdot(q,wv)*q
    b=np.linalg.norm(wv); be.append(b); Q.append(wv/b); wv=Hv(Q[-1])
  T=np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1); e,u=np.linalg.eigh(T)
  v=sum(u[i,0]*Q[i] for i in range(len(al))); v/=np.linalg.norm(v)
  print('restart',rest,'E',e[0],'time %.0f'%(time.time()-t0)); sys.stdout.flush()
# observables
a=np.tensordot(Sm,v,axes=([1],[0])); a=np.tensordot(a,Sm,axes=([1],[1])); a=np.tensordot(a,Sm,axes=([1],[1])); psi=a.reshape(27,8,27,8,27,8)
p=(abs(psi)**2).sum((1,3,5))
pab=p.sum(2); P0=np.trace(pab)
D=np.linalg.norm(X[:,None]-X[None],axis=2)
ir=(pab*np.where(D==0,1.8823,1/np.where(D==0,1,D))).sum()
rho=p.sum((1,2)); rms=np.sqrt(rho@((X-1)**2).sum(1))
print('sig %.2f: same-site %.4f <1/r> %.3f rms %.3f <L_Y> %.2f'%(sig,P0,ir,rms,(p*LY).sum()))
