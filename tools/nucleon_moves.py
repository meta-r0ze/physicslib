#!/usr/bin/env python3
"""Rate and inertia of a nucleon for n sets of readers of a triangle (src/HadronAction/PriceOut.lean). No measured number goes in.

The quarks are those of tools/nucleon_scaling.py. The price of a line of 1 to 4 links is from tools/link_price.cpp, and past that it goes on alike.
A pair pays half of a line, so three quarks pay half of three lines. The inertia M is that of a whole with the common speed, E(P)^2 = M^2 + P^2,
with P = 0.4. It has an error that goes as one over the fourth power of N. N = 14 takes a minute for each n.

    python3 tools/nucleon_moves.py N n [n ...]
"""
import pathlib,sys,numpy as np
src=open(pathlib.Path(__file__).resolve().parent/'nucleon_scaling.py').read()
N=int(sys.argv[1]); T={1.0:[4.7,9.4,14.1,18.8],2.0:[2.53,4.4,6.2,8.0],2.1:[2.21,3.9,5.5,7.1],2.15:[2.0,3.48,4.9,6.32],2.2:[1.79,3.05,4.3,5.55],2.25:[1.49,2.45,3.25,4.05],2.3:[1.048,1.53,1.92,2.31]}
sel=[float(a) for a in sys.argv[2:]]; sys.argv=['x',str(N)]; g={}
exec(src.split('for s in map(float')[0],g)
from scipy.fft import fftn,ifftn
from scipy.sparse.linalg import LinearOperator,eigsh
V=g['V'];D=g['D'];dist=g['dist'].astype(int);links=g['links'].astype(int);r2=g['r2'];six=g['six'];B=g['B'];t0=g['t']
def E(k):
    u=k@six.T; P=2*np.sin(u)@(six@B)/2**.5; W=2*(1-np.cos(u)).sum(-1); return t0*np.sqrt((P*P).sum(-1)+W*W)
mom=2*np.pi*g['x']/N
def kin(P):
    q=B@np.array(P,float); e1=E(mom+q/3); return (e1[:,None]+e1[None]+E(q/3-(mom[:,None]+mom[None]))).reshape(D+D)
one=dist[0]
for n in sel:
  t=T[n]; tab=np.array([0]+t+[t[3]+(t[3]-t[2])*k for k in range(1,40)]); d=tab[one]; pot=.5*(d[:,None]+d[None]+tab[dist])
  out=[]; v0=np.exp(-links.astype(float)).ravel()+0j
  for p in (0,.4):
    kk=kin([p,0,0]); H=lambda v:(ifftn(fftn(v.reshape(D+D),workers=2)*kk,workers=2).reshape(V,V)+pot*v.reshape(V,V)).ravel()
    e,v=eigsh(LinearOperator((V*V,)*2,matvec=H,dtype=complex),v0=v0,k=1,which='SA',tol=1e-9,ncv=12); v0=v[:,0]
    if p==0: pr=abs(v0.reshape(V,V))**2; r=(pr*r2).sum()**.5
    out.append(e[0])
  m=[(p*p-(o-out[0])**2)/(2*(o-out[0])) for p,o in ((.4,out[1]),)]
  print(f'N {N} n {n}: rate {out[0]:.4f} inertia {m[0]:.2f}  size {r:.3f} inertia*size {m[0]*r:.2f}',flush=True)
