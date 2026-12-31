#!/usr/bin/env python3
"""Three carriers with the colour string between them, in the 3^3 cube (comparison tool, scalar model).

The carrier tools take the three carriers as independent in a free cube (the bag reading: the
colour field is only the wall). This tool adds the field between them at the derived coupling:
strong coupling, g^2 = 4, so one fundamental flux link costs g^2 C_F / 2 = 2.67 / a, and a colour
singlet's three flux lines meet at a junction; on the lattice the least total length is
L_Y = sum over axes of (max - min) of the three coordinates. The carriers are spinless walkers with
hop t on the cube (hard wall); t = 0.479 / a makes one walker's ground kinetic energy equal the Dirac
carrier's E0 = 0.8412 / a. Exact ground state of the 27^3 three-walker problem (Lanczos).

Compared at fixed one-carrier size (the charge radius fixes the size, so pair quantities are
scaled by the one-body rms): same-site pair probability (sets <delta>) and <1/r>.

Result (sigma_link = 2.67/a): same-site probability 0.65 against 0.053 free; at fixed one-body rms
<delta> is 2.5x the free value and <1/r> 1.3x. Superseded by tools/three_carrier_string_dirac.py:
with Dirac carriers and the nucleon's mass budget, the derived-strength string costs about 1.5 GeV,
and the string the mass allows (about 0.05/a) gains under 10%. Scalar model: spin and the Dirac
structure are left out; t is matched, not derived.

The 2.67 is g^2 C_F / 2 at g^2 = 4, from the formula for squares on a cube. The triangles of D4 do not have it:
g^2 is 2 or 1/3 there, by how often a triangle is read (src/E8Action/GaugePriceScale.lean).

Usage: python3 tools/three_carrier_string.py   (numpy only)
"""
import numpy as np, itertools
n=3; sites=list(itertools.product(range(n),repeat=3)); V=len(sites); idx={s:i for i,s in enumerate(sites)}
X=np.array(sites,float)
A=np.zeros((V,V))
for s in sites:
  for k in range(3):
    for d in (-1,1):
      y=list(s); y[k]+=d
      if 0<=y[k]<n: A[idx[s],idx[tuple(y)]]=1
P=X[np.array(list(itertools.product(range(V),repeat=3)))]
LY=(P.max(1)-P.min(1)).sum(1)
cm=P.mean(1)
D=np.linalg.norm(X[:,None]-X[None],axis=2)
def Hv(v,t,sig):
  w=v.reshape(V,V,V)
  k=np.einsum('ia,ajk->ijk',A,w)+np.einsum('ja,iak->ijk',A,w)+np.einsum('ka,ija->ijk',A,w)
  return (-t*k).ravel()+sig*LY*v
def ground(t,sig,m=120):
  rng=np.random.default_rng(0); v=rng.random(V**3); v/=np.linalg.norm(v)
  for _ in range(4):           # restarted Lanczos
    Q=[v]; al=[]; be=[]; w=Hv(v,t,sig)
    for j in range(m):
      a=Q[-1]@w; al.append(a); w=w-a*Q[-1]-(be[-1]*Q[-2] if be else 0)
      for q in Q: w-=(q@w)*q
      b=np.linalg.norm(w)
      if b<1e-12: break
      be.append(b); Q.append(w/b); w=Hv(Q[-1],t,sig)
    T=np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1)
    e,u=np.linalg.eigh(T); v=np.array(Q[:len(al)]).T@u[:,0]; v/=np.linalg.norm(v)
  return e[0],v
t=0.479
res={}
for sig in (0.0,0.5,1.0,2.67):
  E,v=ground(t,sig); p=v**2; p3=p.reshape(V,V,V); pab=p3.sum(2)
  P0=np.trace(pab); ir=(pab*np.where(D==0,1.8823,1/np.where(D==0,1,D))).sum()
  rho=p3.sum((1,2)); rms=np.sqrt(rho@((X-1)**2).sum(1))
  res[sig]=(P0,ir,rms)
  print('sigma_link %.2f/a: E %.3f  same-site %.4f  <1/r> %.3f/a  one-body rms %.3f  <L_Y> %.2f'%(sig,E,P0,ir,rms,p@LY))
P00,ir0,r0=res[0.0]
for sig in (0.5,1.0,2.67):
  P0,ir,r=res[sig]
  print('sigma_link %.2f/a at fixed one-body rms: <delta> x%.2f  <1/r> x%.2f'%(sig,P0/P00*(r/r0)**3,ir/ir0*(r/r0)))
