#!/usr/bin/env python3
"""Lightest mass from a one-leg resonance lift (PMAction TODO, Admission: light mass per generation).

The wire M = diag(s,k,k) (delta + cyc(1,1,1) + eps e_jj) diag(s,1,1) on the resonance delta = -1,
k = alpha/2 (tools/protocol_readout_scan.py setup; ResonanceLift.shifted). For each protocol s is
fitted to m2/m3 (data), then m1/m3 is read at a given eps. Test: is eps one event, 1/43, for every
protocol? Result: m1/m3 is linear in eps and nearly leg-independent; the eps each protocol needs
is e 4.9/43, d 19.1/43, u 0.62/43. No single eps fits. numpy only.
"""
import numpy as np
a=1/137.035999; k=a/2; d=-1.0
def M(s,eps,j,kk=k):
    X=d*np.eye(3,dtype=complex); X[1,0]+=1; X[2,1]+=1; X[0,2]+=1
    X[j,j]+=eps
    return np.diag([s,kk,kk])@X@np.diag([s,1,1])
def sv(Mx): return np.sort(np.linalg.svd(Mx,compute_uv=False))
def bisect(f,lo,hi,n=200):
    flo=f(lo)
    for _ in range(n):
        mid=np.sqrt(lo*hi); fm=f(mid)
        if (fm>0)==(flo>0): lo,flo=mid,fm
        else: hi=mid
    return np.sqrt(lo*hi)
data={'e':(0.0595,2.9e-4),'d':(0.0199,1.1e-3),'u':(0.00372,1.3e-5)}
for eps_name,eps in [('1/43',1/43),('1/(2*43)',1/86),('alpha',a),('1/43^2',1/43**2)]:
  print('eps =',eps_name)
  for j in range(3):
    row=[]
    for p,(r23,r13) in data.items():
        # fit s so m2/m3 matches (scan grid for sign changes)
        ss=np.logspace(-3,3,3000); f=lambda s: sv(M(s,eps,j))[1]/sv(M(s,eps,j))[2]-r23
        vals=[f(s) for s in ss]; roots=[]
        for i in range(len(ss)-1):
            if vals[i]*vals[i+1]<0: roots.append(bisect(f,ss[i],ss[i+1]))
        out=[]
        for s in roots[:2]:
            w=sv(M(s,eps,j)); out.append(f"s={s:.3g} m1/m3={w[0]/w[2]:.2e}")
        row.append(f"{p}(data {r13:.1e}): "+"; ".join(out))
    print(f"  leg {j}:"); [print('    ',x) for x in row]
print("needed eps per protocol (leg 0), s fitted at that eps:")
for p,(r23,r13) in data.items():
    def g(eps):
        ss=np.logspace(-3,3,3000); f=lambda s: sv(M(s,eps,0))[1]/sv(M(s,eps,0))[2]-r23
        vals=[f(s) for s in ss]
        for i in range(len(ss)-1):
            if vals[i]*vals[i+1]<0:
                s=bisect(f,ss[i],ss[i+1]); w=sv(M(s,eps,0)); return w[0]/w[2]-r13
    e=bisect(g,1e-4,10,80)
    print(f"  {p}: eps={e:.4g} = {e*43:.3g}/43")
