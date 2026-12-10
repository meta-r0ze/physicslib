#!/usr/bin/env python3
"""Isospin splittings of the baryon octet from the confined carriers (comparison tool).

Boundary row of the nucleon ledger, read physically: content (each d above u by delta) plus the
electromagnetic pair energy of the three carriers, all in the 3^3 ground mode at a = 0.692 fm:
  Coulomb   alpha e_i e_j <1/r>           (<1/r>: independent carriers, same-cell average 1.8823/a)
  magnetic  -(8 pi/3) alpha e_i e_j <delta> sigma_i.sigma_j / (4 m_i m_j)
with m_u = m_d = M_N/3 and m_s = M_N/3 + (sigma/2)alpha^-1 (the whole's-share inertia) and, for
q_a q_a q_b with S = 1/2, <sigma_a.sigma_a> = 1, <sigma_a.sigma_b> = -2.
n - p fixes delta; Sigma- - Sigma+ and Xi- - Xi0 are then predictions (Coleman-Glashow holds for
any such rule).

Result: EM gives n - p = -0.41 MeV (the electromagnetic part is negative, as in lattice QCD+QED),
delta = 1.70 MeV, and Sigma- - Sigma+ = 4.0 (data 8.08), Xi- - Xi0 = 2.7 (data 6.85): half of data.
Two numbers fit all three (delta = 3.12 MeV, alpha<1/r> = 5.5 MeV), so the carrier's <1/r> = 0.95
fm^-1 is about 4x too small. Same pattern as N-Delta: pair quantities at short distance (<delta>,
<1/r>) are too small for independent carriers.

Usage: python3 tools/isospin_splittings.py
"""
import numpy as np, itertools
src=open("tools/confined_walk.py").read().split('for n in (3,5):')[0]
exec(src)
n=3;Ns=[]
for j in range(3):
  M,sites=Nw(n,j,'0');Ns.append(M)
V=27;H=np.kron(np.eye(V),H0)-sum(Ns)
w,Vv=np.linalg.eigh(H);e0=w[w>1e-7].min();sub=Vv[:,np.isclose(w,e0,atol=1e-6)]
rho=(abs(sub[:,0])**2).reshape(V,8).sum(1); rho/=rho.sum()
X=np.array(sites,float)
a=0.692; hc=197.3269804; al=1/137.035999
d2=sum(rho**2)/a**3            # fm^-3
inv=0
for i in range(V):
  for j in range(V):
    inv+=rho[i]*rho[j]*(1.8823 if i==j else 1/np.linalg.norm(X[i]-X[j]))
inv/=a                          # fm^-1
print('<delta> %.3f fm^-3  <1/r> %.3f fm^-1'%(d2,inv))
MN=938.92; mu=MN/3; ms=mu+175.06
C=al*hc*inv                     # MeV, Coulomb per unit e_i e_j
Mag=(8*np.pi/3)*al*hc**3*d2/4   # MeV*MeV^2 : divide by m_i m_j
def em(ea,ma,eb,mb):  # q_a q_a q_b, S=1/2
  coul=C*(ea*ea+2*ea*eb)
  mag=-Mag*(ea*ea/(ma*ma)*1+2*ea*eb/(ma*mb)*(-2))
  return coul,mag
eu,ed,es=2/3,-1/3,-1/3
B={'p':(eu,mu,ed,mu,1),'n':(ed,mu,eu,mu,2),'S+':(eu,mu,es,ms,0),'S-':(ed,mu,es,ms,2),'X0':(es,ms,eu,mu,0),'X-':(es,ms,ed,mu,1)}
E={k:sum(em(*v[:4])) for k,v in B.items()}
for k,v in B.items(): print(k,'coul %.3f mag %.3f'%em(*v[:4]))
nd={k:v[4] for k,v in B.items()}
# n-p fixes delta
dem=E['n']-E['p']; delta=1.2933-dem
print('EM n-p %.3f MeV -> content delta = %.3f MeV'%(dem,delta))
for a_,b_,dat in (('S-','S+',8.08),('X-','X0',6.85)):
  pred=(nd[a_]-nd[b_])*delta+E[a_]-E[b_]
  print('%s-%s: pred %.2f  data %.2f'%(a_,b_,pred,dat))
