#!/usr/bin/env python3
"""Is the Delta an N-pi resonance on the substrate? (comparison tool, not a Lean theorem)

The Delta lies above N + pi, so it fails Margin against strong decay (HadronsSubstrate SpinFlavor: the
neutron and the charged pion pass this test, the Delta does not). A state that fails Margin does not
persist, so it may be only a resonance of the N-pi channel. This tool tests that with the pion
vertex already fixed by the carrier (tools/carrier_pion_cloud.py): coupling g_A m_pi/(2 f_pi), form
factor v(k) = s(k)/s(0) from the carrier's Sigma_z density on the 3^3 cube (cells convention),
f_pi = v/1890, m_pi = 139.570 MeV. Static (Chew-Low) P33 channel, crossing weight 4/3, first N/D
iteration: D(w) = 1 - (lam w/pi) P int dw' q'^3 v'^2 / (w'^2 (w' - w)), lam = (4/3) f^2/m_pi^2,
f^2 = (g_A m_pi/(2 f_pi))^2/(4 pi). Resonance where Re D = 0; effective range 1/w_r =
(lam/pi) int dw' q'^3 v'^2/w'^3.

Result: at a = 0.692 fm the carrier form factor is soft (v^2 = 0.46 at 300 MeV, 0.02 at 600 MeV),
and w_r = 5.8 GeV. The Delta (w_r = 271-293 MeV above N) would need a below 0.1 fm (w_r = 352 MeV at 0.1 fm). So on this
substrate the Delta is not N + pi alone: it has a three-carrier core of its own, as in the cloudy bag.

Usage: python3 tools/delta_npi_resonance.py
"""
import numpy as np
src=open("tools/confined_walk.py").read().split('for n in (3,5):')[0]
exec(src)
n=3;Ns=[]
for j in range(3):
  M,sites=Nw(n,j,'0');Ns.append(M)
V=len(sites);H=np.kron(np.eye(V),H0)-sum(Ns)
w,Vv=np.linalg.eigh(H);pos=np.where(w>1e-7)[0];e0=w[pos].min()
gs=np.where(np.isclose(w,e0,atol=1e-6))[0];sub=Vv[:,gs]
SzD=np.kron(np.eye(2*V),Sz4);S=sub.conj().T@SzD@sub;ws,vs=np.linalg.eigh(S);up=sub@vs[:,1]
rho=np.array([np.real(np.vdot(up[8*i:8*i+8],np.kron(np.eye(2),Sz4)@up[8*i:8*i+8])) for i in range(V)])
X=np.array(sites)-1.0
rng=np.random.default_rng(1);dirs=rng.normal(size=(400,3));dirs/=np.linalg.norm(dirs,axis=1)[:,None]
hbarc=197.3269804;mpi=139.570411;fpi=130.275/np.sqrt(2);gA=1.2857
def v2(k,a):
  kk=k*a/hbarc*dirs
  s=(np.exp(1j*kk@X.T)@rho)*np.prod(np.sinc(kk/2/np.pi),axis=1)
  return np.mean(abs(s)**2)/rho.sum()**2
f2=(gA*mpi/(2*fpi))**2/(4*np.pi); lam=4/3*f2/mpi**2
qs=np.linspace(1e-3,4000,1500); om=np.sqrt(qs**2+mpi**2)
print('s(0) = %.4f  f^2 = %.4f'%(rho.sum(),f2))
print('v^2 at 300, 600 MeV (a = 0.692 fm): %.3f %.3f'%(v2(300,.692),v2(600,.692)))
for a in (.692,.3,.2,.15,.1):
  vv=np.array([v2(q,a) for q in qs])
  I=np.trapezoid(qs**3*vv/om**3*(qs/om),qs)
  print('a = %.3f fm   w_r = %6.0f MeV'%(a,np.pi/(lam*I)))
