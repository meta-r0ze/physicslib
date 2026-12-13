#!/usr/bin/env python3
"""Open tests of the pair spin price (HadronsSubstrate TODO §0: mass scaling, flavor-neutral mesons).

1. Mass scaling of a strange-strange pair: product r_i r_j (r^2, SpinFlip) against "heavier part
   only" (r). Heavy-light data (D_s* - D_s ~ D* - D, Omega_c* - Omega_c ~ Sigma_c* - Sigma_c) favour
   "heavier only"; Omega, phi favour the product; phi - eta_s (lattice eta_s 688.5) needs r^1.41.
2. eta / eta-prime from one annihilation amplitude A in the (n nbar, s sbar) basis, with eta_s from
   SpinFlip: no single A gives both (eta_s comes out 762 against the lattice 688.5; item 1).

Usage: python3 tools/spin_scaling_tests.py
"""
import math
me=0.51099895; ainv=137.035999177
p,n=1836.15267343,1838.68366173
ml=(p+n)/6*me; ds=2.5*ainv*me; ms=ml+ds; r=ml/ms
L=math.pi*43*me; kb=3*L/4; km=9*L/4
for rule,fss in (('product r^2',r*r),('heavier r',r)):
  print('--',rule)
  SB={'N':(-3,0,0,0),'Lambda':(-3,0,0,1),'Sigma':(1,-4,0,1),'Xi':(0,-4,1,2),'Delta':(3,0,0,0),'Sigma*':(1,2,0,1),'Xi*':(0,2,1,2),'Omega':(0,0,3,3)}
  db={'N':938.92,'Lambda':1115.683,'Sigma':1193.15,'Xi':1318.28,'Delta':1232,'Sigma*':1384.58,'Xi*':1533.4,'Omega':1672.45}
  S=lambda t,k:k*(t[0]+t[1]*r+t[2]*fss)+t[3]*ds
  out=[]
  for b in SB:
    pr=db['N']+S(SB[b],kb)-S(SB['N'],kb); out.append('%s %+.2f%%'%(b,100*(pr/db[b]-1)))
  print(' '.join(out))
  pi=(2*139.570+134.977)/3
  phi=pi+S((0,0,1,2),km)-S((-3,0,0,0),km); etas=pi+S((0,0,-3,2),km)-S((-3,0,0,0),km)
  print('phi %.1f (1019.5)  eta_s %.1f (688.5)  phi-eta_s %.1f (331)'%(phi,etas,phi-etas))
import numpy as np
def brentq(f,a,b):
  fa=f(a)
  for _ in range(200):
    m=(a+b)/2; fm=f(m)
    if (fm>0)==(fa>0): a,fa=m,fm
    else: b=m
  return (a+b)/2
me=0.51099895; ainv=137.035999177
p,n=1836.15267343,1838.68366173
ml=(p+n)/6*me; ds=2.5*ainv*me; ms=ml+ds; r=ml/ms
L=math.pi*43*me; km=9*L/4
pi=(2*139.570+134.977)/3
mss=pi+2*ds+km*(-3*r*r+3)   # eta_s from SpinFlip
print('eta_s (ss pseudoscalar) %.1f (lattice 688.5)'%mss)
for sq in (False,True):
  def eig(A):
    if sq:
      M=np.array([[pi**2+2*A,math.sqrt(2)*A*r],[math.sqrt(2)*A*r,mss**2+A*r*r]]); return np.sqrt(np.linalg.eigvalsh(M))
    M=np.array([[pi+2*A,math.sqrt(2)*A*r],[math.sqrt(2)*A*r,mss+A*r*r]]); return np.linalg.eigvalsh(M)
  for tgt,lab in ((547.862,'eta'),(957.78,"eta'")):
    idx=0 if lab=='eta' else 1
    A=brentq(lambda A: eig(A)[idx]-tgt,1e-3,5e6 if sq else 5000)
    print('mass^2' if sq else 'mass','fit to',lab,'A=%.4g'%A,'-> eta %.1f eta\' %.1f'%tuple(eig(A)))
