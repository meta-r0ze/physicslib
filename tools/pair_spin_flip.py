#!/usr/bin/env python3
"""Spin steps of hadrons from the pair flip price (comparison tool; E8Action PairSubRecord,
HadronsSubstrate SpinFlip).

Rule (E8Action PairSubRecord): an aligned (spin-1) pair holds an orientation; a spin-0 pair holds
none (PairSpin). The held orientation is re-established on every pair state the composite cannot
tell apart: a qq pair in a baryon is colour-antisymmetric, C(3,2) = 3 states; a q qbar pair is
distinguishable, 3 x 3 = 9 states (PersistenceMechanics.PairStates). A hadron's binding lines are
full, so each state costs one line, pi Delta electron masses, scaled by the parts' own mass ratios
r_i r_j to the light part (r = m_l/m_s, m_l = (m_p+m_n)/6, m_s = m_l + (sigma/2) alpha^-1).

So one light flip costs 3 lines in a baryon, 9 in a meson. No fitted input.
Data: PDG 2024 (Breit-Wigner masses; isospin averages where noted).

Spectrum (HadronsSubstrate SpinFlip): signed price per sigma_i.sigma_j unit, 3/4 line (baryon) and 9/4
line (meson); a hadron is the nucleon (pion) plus (sigma/2) alpha^-1 per strange part plus the change
in its spin price.

Usage: python3 tools/pair_spin_flip.py
"""
import math
me=0.51099895; ainv=137.035999177; Delta=43; sigma=5
p,n=1836.15267343,1838.68366173
ml=(p+n)/6; ms=ml+(sigma/2)*ainv; r=ml/ms
line=math.pi*Delta*me
qq=3*line; qqbar=9*line
print('line = pi Delta m_e = %.3f MeV; r = m_l/m_s = %.5f'%(line,r))
print('one light flip: baryon %.1f MeV (3 lines), meson %.1f MeV (9 lines)'%(qq,qqbar))
# aligned-pair weights (light-light, light-strange, strange-strange)
B={'N':(1.5,0,0),'Delta':(3,0,0),'Lambda':(0,1.5,0),'Sigma':(1,0.5,0),'SigmaS':(1,2,0),
   'Xi':(0,0.5,1),'XiS':(0,2,1)}
def cost(b):
  a,b2,c=B[b]; return qq*(a+b2*r+c*r*r)
rows=[('Delta - N','Delta','N',(1232-938.92,1210-938.92)),
      ('Sigma - Lambda','Sigma','Lambda',(1193.15-1115.683,)),
      ('Sigma* - Sigma','SigmaS','Sigma',(1384.58-1193.15,)),
      ('Xi* - Xi','XiS','Xi',(1533.4-1318.28,))]
for lab,x,y,d in rows:
  pr=cost(x)-cost(y)
  print('  %-15s %7.1f MeV  data %s'%(lab,pr,' / '.join('%.1f (%+.1f%%)'%(v,100*(pr/v-1)) for v in d)))
# heavy baryons: spin-averaged Sigma_Q - Lambda_Q is one light flip in a baryon
SQ={'c':((2*2518.41+2453.97)/3,2286.46),'b':((2*(5830.32+5834.74)/2+(5810.56+5815.64)/2)/3,5619.60)}
for q,(s,l) in SQ.items():
  v=s-l; print('  Sigma_%s - Lambda_%s (spin avg) %7.1f MeV  data %.1f (%+.1f%%)'%(q,q,qq,v,100*(qq/v-1)))
print('  lattice bad - good ud diquark %.1f MeV  data 198(4) (%+.1f%%)'%(qq,100*(qq/198-1)))
# mesons
for lab,pr,d in (('K* - K',qqbar*r,((891.67-493.677)+(895.55-497.611))/2),
                 ('rho - pi',qqbar,775.26-(2*139.570+134.977)/3)):
  print('  %-15s %7.1f MeV  data %.1f (%+.1f%%)'%(lab,pr,d,100*(pr/d-1)))

print('spectrum (from the nucleon and the pion):')
ds=(sigma/2)*ainv*me; kb=3*line/4; km=9*line/4
SB={'N':(-3,0,0,0),'Lambda':(-3,0,0,1),'Sigma':(1,-4,0,1),'Xi':(0,-4,1,2),
   'Delta':(3,0,0,0),'Sigma*':(1,2,0,1),'Xi*':(0,2,1,2),'Omega':(0,0,3,3)}
db={'N':938.92,'Lambda':1115.683,'Sigma':1193.15,'Xi':1318.28,'Delta':1232,'Sigma*':1384.58,'Xi*':1533.4,'Omega':1672.45}
def S(t,k):
  a,b2,c,ns=t; return k*(a+b2*r+c*r*r)+ns*ds
for b in SB:
  pr=db['N']+S(SB[b],kb)-S(SB['N'],kb); print('  %-7s %8.1f  data %8.1f (%+.2f%%)'%(b,pr,db[b],100*(pr/db[b]-1)))
pi=(2*139.570+134.977)/3
SM={'pi':(-3,0,0,0),'rho':(1,0,0,0),'K':(0,-3,0,1),'K*':(0,1,0,1),'phi':(0,0,1,2)}
dm={'rho':775.26,'K':(493.677+497.611)/2,'K*':(891.67+895.55)/2,'phi':1019.461}
for m in dm:
  pr=pi+S(SM[m],km)-S(SM['pi'],km); print('  %-7s %8.1f  data %8.1f (%+.2f%%)'%(m,pr,dm[m],100*(pr/dm[m]-1)))
# HadronForm test: the paper's open line cost sigma*l cells (orbit one) against sigma*l/2 + spin
phiA=pi+2*(2*ds)+9*line*r*r
print('phi with open sigma*l cells + one flip: %.1f MeV (data %.1f, %+.1f%%)'%(phiA,dm['phi'],100*(phiA/dm['phi']-1)))
