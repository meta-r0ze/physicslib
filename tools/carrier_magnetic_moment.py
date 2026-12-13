#!/usr/bin/env python3
"""Nucleon magnetic moments: confined carrier core plus its pion cloud (comparison tool).

Same static cloud as tools/carrier_pion_cloud.py (vertex from the on-site spin density, E8 f_pi and
m_pi, N and Delta intermediates with the Delta 293 MeV above N), at the spacing fixed by the charge
radius (a = 0.692 fm). First order in the cloud:
  mu_B = Z <mu_core>_B + sum_b kap w_b <G Pb mu_core Pb G>_B + mu_pi,
  mu_core = mu0 sum_q Q_q sigma_z^q   (SU(6) spin-flavor; mu0 = moment of a unit-charge carrier
                                       in the spin-up ground mode, tools/proton_moment.py),
  mu_pi   = pion orbital moment, Q_pi L_z m_p/omega per pion (p-wave, Cartesian basis),
with Z = 1 - P_cloud. mu0 three ways: the on-site current alpha_j (PM's native current,
E8Action NativeExternal.native_current: alpha_j = dH/dp_j), the lattice link current (not native,
for comparison), and the whole's share: each carrier's magnetic inertia is its share of the whole,
M_N/3 (the parts' own masses do not enter, HadronsSubstrate OVERVIEW), mu0 = 3 m_p/M_N n.m.
No centre-of-mass or recoil correction.

Result at a = 0.692 fm (data 2.793, -1.913):
  on-site 1.83, -1.29 (0.65 of data);  link 1.17, -0.85;  whole share 2.72, -1.88 (-2.7%, -1.9%).

Usage: python3 tools/carrier_magnetic_moment.py   (needs numpy)
"""
import numpy as np, itertools
exec(open('tools/carrier_pion_cloud.py').read().split("for a in (0.68,0.65")[0].split('"""',2)[2].replace("from scipy.integrate import quad",""))
mp=938.272
# carrier moment per unit charge (lattice units), link and on-site currents
src=open('tools/confined_walk.py').read().split('for n in (3,5):')[0]
ns={}; exec(src,ns)
Ns=[]
for j in range(3): Mw,sts=ns['Nw'](3,j,'0'); Ns.append(Mw)
Vn=27; Hn=np.kron(np.eye(Vn),ns['H0'])-sum(Ns); c0=1
Xo=[np.kron(np.diag([x[j]-c0 for x in sts]).astype(float),np.eye(8)) for j in range(3)]
vv=[1j*(Hn@Xo[j]-Xo[j]@Hn) for j in range(3)]
al8=[np.kron(np.eye(2*Vn),a_) for a_ in ns['al']]
ww,VV=np.linalg.eigh(Hn); ee=ww[ww>1e-7].min(); sub=VV[:,np.isclose(ww,ee,atol=1e-6)]
SzN=np.kron(np.eye(2*Vn),ns['Sz4']); Sm=sub.conj().T@SzN@sub; wsm,vsm=np.linalg.eigh((Sm+Sm.conj().T)/2); upv=sub@vsm[:,-1]
def mom(J):
  Mz=(Xo[0]@J[1]-Xo[1]@J[0]+J[1]@Xo[0]-J[0]@Xo[1])/4
  return abs((upv.conj()@Mz@upv).real)
m_link,m_site=mom(vv),mom(al8)
# spin-flavor operators
Qq=np.diag([2/3,-1/3]); sz2=np.diag([1,-1])
MU=sum(op1(np.kron(sz2,Qq),k) for k in range(3))   # sum_q Q_q sigma_z^q
Nst,Dst=states()
Nn=None
# neutron: lower isospin of proton
tm=np.array([[0,0],[1,0]]); Tm=sum(op1(np.kron(np.eye(2),tm),k) for k in range(3))
Nn=Tm@Nst; Nn=Nn/np.linalg.norm(Nn)
print('SU(6) <sum Q sigma_z>: p %.4f  n %.4f'%((Nst.conj()@MU@Nst).real,(Nn.conj()@MU@Nn).real))
sxx=[sx,sy,sz]; Sop=[sum(op1(np.kron(si/2,np.eye(2)),k) for k in range(3)) for si in sxx]; S2=sum(o@o for o in Sop)
w_,v_=np.linalg.eigh(Sym); symB=v_[:,np.isclose(w_,1)]
s2=symB.conj().T@S2@symB; e_,u_=np.linalg.eigh(s2); vecs=symB@u_
PN=vecs[:,np.isclose(e_,0.75)]; PN=PN@PN.conj().T; PD=vecs[:,np.isclose(e_,3.75)]; PD=PD@PD.conj().T
rng=np.random.default_rng(1); dirs=rng.normal(size=(1500,3)); dirs/=np.linalg.norm(dirs,axis=1)[:,None]
Xs=np.array(sites)-c
def s2avg(k,a):
  kv=dirs*k*a/hbarc; ph=np.exp(1j*kv@Xs.T)@rho; cell=np.prod(np.sinc(kv/(2*np.pi)),axis=1)
  return np.mean(np.abs(ph*cell)**2)
kap=4/(3*fpi**2); dND=293.0
eps3=np.zeros((3,3)); eps3[0,1]=1; eps3[1,0]=-1
def moments(a):
  ks=np.linspace(1e-3,40*hbarc/a,1200); S=np.array([s2avg(k,a) for k in ks]); om=np.sqrt(ks**2+mpi**2)
  out={}
  for name,st in (('p',Nst),('n',Nn)):
    P=0; core_in=0; mupi=0
    for Pb,dB in ((PN,0.0),(PD,dND)):
      w=np.trapezoid(ks**4*S/(om*(om+dB)**2),ks)/(4*np.pi**2)
      wm=np.trapezoid(ks**4*S/(om**2*(om+dB)**2),ks)/(4*np.pi**2)*mp
      P+=kap*w*sum(np.real(st.conj()@G[(i,b)]@Pb@G[(i,b)]@st) for i in range(3) for b in range(3))
      core_in+=kap*w*sum(np.real(st.conj()@G[(i,b)]@Pb@MU@Pb@G[(i,b)]@st) for i in range(3) for b in range(3))
      mupi+=-kap*wm*sum(eps3[i,j]*eps3[a_,b]*np.real(st.conj()@G[(i,a_)]@Pb@G[(j,b)]@st)
                        for i in range(3) for j in range(3) for a_ in range(3) for b in range(3))
    out[name]=(P,np.real(st.conj()@MU@st),core_in,mupi)
  return out
for a in (0.621,0.692):
  f=2*mp*a/hbarc
  o=moments(a)
  for lab,m0 in (('link',m_link*f),('on-site',m_site*f),('share',3*mp/938.92)):
    res=[]
    for name in 'pn':
      P,bare,cin,mpi_=o[name]
      res.append(((1-P)*bare+cin)*m0+mpi_)
    print('a=%.3f fm %-7s mu0=%.3f | core only p %.3f n %.3f | + cloud: p %.3f n %.3f (pion orbital p %+.3f) | P_cloud %.3f | data 2.793 -1.913'%(
      a,lab,m0,o['p'][1]*m0,o['n'][1]*m0,res[0],res[1],o['p'][3],o['p'][0]))
