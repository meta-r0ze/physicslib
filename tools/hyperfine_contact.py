#!/usr/bin/env python3
"""Atomic hyperfine splittings from the contact flip (comparison tool; PMAtoms.Hyperfine).

E_flip = (8 pi/3) alpha (g1/2m1)(g2/2m2) |psi(0)|^2, |psi(0)|^2 = (alpha m_red)^3/pi, with the E8
alpha (geometricIndex). Leading order only: the measured splittings also carry the alpha^5 terms
and the moments' anomalies, a few parts in 10^3.

Usage: python3 tools/hyperfine_contact.py
"""
ainv=137.035999212381397212; a=1/ainv
me=0.51099895069e6          # eV
h=4.135667696e-15           # eV s
mp=1836.15267343; mmu=206.7682830
def flipH(mu,M): mr=M/(1+M); return 8/3*a**4*mu*(1/M)*me*mr**3
rows=[('positronium',7/12*a**4*me,203.39169e9),
      ('hydrogen (mu_p 2.79285)',flipH(2.79284734,mp),1420.405751768e6),
      ('hydrogen (PM mu_p core 3)',flipH(3.0,mp),1420.405751768e6),
      ('hydrogen (PM mu_p cloud 2.716)',flipH(2.716,mp),1420.405751768e6),
      ('muonium',flipH(1.0,mmu),4463.302765e6)]
for lab,E,nu in rows:
  print('%-32s %.6e eV = %.6f GHz  data %.6f GHz  (%+.3f%%)'%(lab,E,E/h/1e9,nu/1e9,100*(E/h/nu-1)))
