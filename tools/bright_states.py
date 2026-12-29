"""A small world of light and places for pairs, in one pulse with all phases (E8Transitions.RareBright).

W waves, P places, k units, and random couplings. The start is spread over a quarter of the states. The script compares the best chance
for b units in one wave, over many times, with the bound of `never_runs`. Numerical check, no input.
"""
import numpy as np, itertools
from scipy.linalg import expm
rng=np.random.default_rng(0)
W,P,k=4,3,6
S=[(f,n) for f in itertools.product((0,1),repeat=P) for n in itertools.product(range(k+1),repeat=W) if sum(n)+2*sum(f)==k]
ix={s:i for i,s in enumerate(S)};D=len(S)
H=np.zeros((D,D),complex)
g=rng.normal(size=(P,W,W))+1j*rng.normal(size=(P,W,W))
for (f,n) in S:
  for p in range(P):
    if f[p]: continue
    for i in range(W):
      for j in range(i,W):
        m=list(n);a=1.
        if m[i]==0: continue
        a*=m[i]**.5;m[i]-=1
        if m[j]==0: continue
        a*=m[j]**.5;m[j]-=1
        ff=list(f);ff[p]=1
        q=ix[(tuple(ff),tuple(m))];H[q,ix[(f,n)]]+=g[p,i,j]*a
H=H+H.conj().T
r=k/(k+W-1)
print("states",D,"r",round(r,3))
for b in (2,4,6):
  T=[i for i,s in enumerate(S) if s[1][0]>=b]
  worst=0
  sub=rng.permutation(D)[:D//4]  # start spread over a quarter of the states: s = 4
  M=np.zeros((D,D),complex);M[sub,sub]=1/len(sub)
  for t in np.linspace(0,8,60):
    U=expm(-1j*H*t);worst=max(worst,np.trace((U@M@U.conj().T)[np.ix_(T,T)]).real)
  print("b",b,"part of states",round(len(T)/D,4),"<= r^b",round(r**b,4),"| best chance in time, s=4:",round(worst,4),"<= ",round(4*len(T)/D,4))
