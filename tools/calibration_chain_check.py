#!/usr/bin/env python3
"""Calibration chain for the charged-lepton protocol (PMAction TODO, Fermion mode).

Lepton data (m_e, m_mu, m_tau). For k = alpha/2 and k = alpha: fit the heavy-label weight s to
m_mu/m_tau and the one-leg lift eps to m_e/m_tau, and print the singular values in hop units.
Every output is the data re-expressed: s, eps and the hop-to-tick factor are fitted, so nothing here
tests the wire. eps*k is nearly constant (eps*43 = 4.84 at alpha/2, 2.497 at alpha). Needs numpy
and tools/resonance_lift_scan.py.
"""
import numpy as np
exec(open(__file__.replace('calibration_chain_check.py','resonance_lift_scan.py')).read().split("data={")[0])
me,mmu,mtau=0.51099895,105.6583755,1776.86
r23=mmu/mtau; r13=me/mtau
def need(kk):
    def M2(s,eps): 
        X=d*np.eye(3,dtype=complex); X[1,0]+=1; X[2,1]+=1; X[0,2]+=1; X[0,0]+=eps
        return np.diag([s,kk,kk])@X@np.diag([s,1,1])
    def fit_s(eps):
        ss=np.logspace(-3,3,3000); f=lambda s: sv(M2(s,eps))[1]/sv(M2(s,eps))[2]-r23
        v=[f(s) for s in ss]
        for i in range(len(ss)-1):
            if v[i]*v[i+1]<0: return bisect(f,ss[i],ss[i+1])
    g=lambda eps: (lambda s: sv(M2(s,eps))[0]/sv(M2(s,eps))[2]-r13)(fit_s(eps))
    e=bisect(g,1e-4,10,100); s=fit_s(e); w=sv(M2(s,e))
    return e,s,w
for name,kk in [('alpha/2',k),('alpha',2*k)]:
    e,s,w=need(kk)
    print(name, f"eps={e:.5f} eps*43={e*43:.4f} s={s:.5f} sv={w}")
