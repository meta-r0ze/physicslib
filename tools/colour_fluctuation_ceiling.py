#!/usr/bin/env python3
"""Ceiling on the colour-fluctuation (Toll) price of N-Delta (comparison tool, not a Lean theorem).

PMAction.ColourSinglet / FlatPersistence: inside a colour singlet the persistent links are flat, and
colour couples to spin only through link fluctuations, which cost Toll. The spin-spin price is
linear in the link fluctuation per colour component, theta^a = -i Tr(T^a (U - U^dag)) (= g A^a at
small g). This tool compares three numbers per link component:

  * perturbative (flat links + one-gluon fluctuation, tools/colour_fluctuation.py, BC=N cube):
    g^2 <diag G_M> with the derived g^2 = 4 (alpha_s = 1/pi);
  * the compact-group ceiling: links uniformly random over SU(3) (Haar; the strongest possible
    fluctuation, beta -> 0) give <theta^a theta^a> = 1/3 exactly (Monte Carlo check below);
  * the value N-Delta = 293 MeV needs: g^2 <diag G_M> scaled by alpha_s(needed)/alpha_s(1/pi).

Result: the perturbative value (1.24) already exceeds the ceiling (1/3), and the needed value is
about 9x the perturbative one, so about 34x the ceiling. A compact link cannot fluctuate that much
at any beta. (The static kernel is the time integral of the correlator; at strong coupling the
correlation time is short, ~1/(g^2 C_A/2), which lowers it further.) So the colour-fluctuation Toll
gives N-Delta of order 30 MeV at most, and with the pion cloud (0-90 MeV, tools/carrier_pion_cloud.py)
leaves at least about 170 MeV of the 293 MeV unpriced.

Usage: python3 tools/colour_fluctuation_ceiling.py
"""
import sys, numpy as np
sys.argv=['x']
exec(open("tools/colour_fluctuation.py").read().split("w,Vv=np.linalg.eigh(H)")[0])
pert=4*np.mean([np.diag(GM[k]).mean() for k in range(3)])
# Haar SU(3) Monte Carlo
rng=np.random.default_rng(0); Nmc=200000
Z=(rng.normal(size=(Nmc,3,3))+1j*rng.normal(size=(Nmc,3,3)))/np.sqrt(2)
Q,R=np.linalg.qr(Z); d=np.diagonal(R,axis1=1,axis2=2); Q=Q*(d/abs(d))[:,None,:]
Q=Q/np.linalg.det(Q)[:,None,None]**(1/3)
lam=[np.array(m,complex) for m in (
 [[0,1,0],[1,0,0],[0,0,0]],[[0,-1j,0],[1j,0,0],[0,0,0]],[[1,0,0],[0,-1,0],[0,0,0]],
 [[0,0,1],[0,0,0],[1,0,0]],[[0,0,-1j],[0,0,0],[1j,0,0]],[[0,0,0],[0,0,1],[0,1,0]],
 [[0,0,0],[0,0,-1j],[0,1j,0]],np.diag([1,1,-2])/np.sqrt(3))]
X=Q-np.conj(np.transpose(Q,(0,2,1)))
th=np.array([(-1j*np.einsum('ij,nji->n',L/2,X)).real for L in lam])
haar=(th**2).mean()
need=2.88   # alpha_s needed for 293 MeV (tools/colour_fluctuation.py at alpha_s = 1/pi)
print('perturbative g^2<G_M> (g^2=4)      %.3f'%pert)
print('Haar ceiling <theta^a theta^a>      %.4f (exact 1/3)'%haar)
print('needed for 293 MeV                  %.2f  (= %.1fx perturbative, %.0fx ceiling)'%(pert*need/0.3183099,need/0.3183099,pert*need/0.3183099/haar))
