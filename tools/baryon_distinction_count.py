#!/usr/bin/env python3
"""Baryon spin steps from the distinction rule (comparison tool; PMAction TODO, task 0).

Rule under test: every coincidence of two identical carriers costs one distinction event, priced by
the cheapest label the composite holds that tells them apart. In a colour singlet every pair
coincides (colour antisymmetric, space symmetric). Spin-flavour is symmetric, so a pair is either
spin 0 and flavour-antisymmetric (told apart by spin and flavour, held: cheap) or spin 1 and
flavour-symmetric (told apart only by colour, read through the singlet's reference: costly). The
extra cost per costly pair is kappa_ij; with each part read at its share of the whole (as for the
magnetic moments, PMHadrons MagneticShare) it scales as 1/(m_i m_j).

Costly (spin-1) pair weights, from <sigma_i.sigma_j> (+1 triplet, -3 singlet), p_t = (s+3)/4:
  N: 1.5 (ud-type); Delta: 3; Lambda: ud 0, us 0.75, ds 0.75; Sigma: ud 1, us 0.25, ds 0.25;
  Sigma*: 3; Xi (uss): ss 1, us 0.25 x2; Xi*: 3.
One input: kappa_ud from Delta - N. Shares: m_l = (m_p+m_n)/6, m_s = m_l + (sigma/2) alpha^-1.
"""
me=0.51099895; a=137.035999212
p,n=1836.152673,1838.683662
ml=(p+n)/6; ms=ml+2.5*a; r=ml/ms
def k(t): return {'ll':1,'ls':r,'ss':r*r}[t]
B={'N':{'ll':1.5},'Delta':{'ll':3},'Lambda':{'ll':0,'ls':1.5},'Sigma':{'ll':1,'ls':0.5},
   'SigmaS':{'ll':1,'ls':2},'Xi':{'ss':1,'ls':0.5},'XiS':{'ss':1,'ls':2},'Omega':{'ss':3}}
def cost(b): return sum(w*k(t) for t,w in B[b].items())
data={'Delta-N':(1232-939.0,1210-939.0),'Sigma-Lambda':(1193.15-1115.68,),'SigmaS-Sigma':(1384.6-1193.15,),'XiS-Xi':(1533.4-1318.3,)}
for lab,DN in (('Breit-Wigner',293.0),('pole',271.0)):
  kud=DN/(cost('Delta')-cost('N'))
  print('%s: kappa_ud = %.1f MeV = %.0f m_e (r = m_l/m_s = %.3f)'%(lab,kud,kud/me,r))
  for name,(x,y) in (('Sigma-Lambda',('Sigma','Lambda')),('SigmaS-Sigma',('SigmaS','Sigma')),('XiS-Xi',('XiS','Xi'))):
    pr=kud*(cost(x)-cost(y)); d=data[name][0]
    print('   %-13s %6.1f MeV  data %6.1f  (%+.0f%%)'%(name,pr,d,100*(pr/d-1)))
