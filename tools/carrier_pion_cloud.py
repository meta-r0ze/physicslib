#!/usr/bin/env python3
"""The confined carrier's pion cloud: N-Delta step and axial charge from one calculation (comparison tool).

Static cloud on the MinimalCube carrier (tools/confined_walk.py, s = 0, 3^3). The pion couples to
each carrier through its axial (on-site spin) density (E8Action ConfinedAxialCurrent), vertex
(1/(2 f_pi)) sum_q tau^a_q sigma_q.k s(k), s(k) = Fourier transform of the carrier's Sigma_z density
(s(0) = <Sigma_z> = 0.826). Spin-flavor algebra as HadronsSubstrate SpinFlavor: G^{ia} = sum_q sigma^i tau^a/4.
Degenerate static intermediates:
  self-energy  Sigma_B = -K <sum G^2>_B,   K = (4/(3 f_pi^2)) (1/4pi^2) int k^4 s^2/omega^2 dk,
  so Delta - N = (3/2) K (sum G^2 = 57/16 on N, 33/16 on Delta);
  axial charge <G33> -> <G33> - (c/2) <sum [G,[G,G33]]>,  c = same with omega^3.
All inputs E8: f_pi = v/1890 = 130.275/sqrt2 MeV, m_pi = 139.570 MeV (CompositeMasses), the bare
(5/3)<Sigma_z> = 1.377. One scale: the cube spacing a. Two conventions for the sites' extent: point
sites with the zone cutoff pi/a, or each site spread over its cell (no cutoff); they agree to 0.5%.

Result at a = r_p / rms = 0.841/1.3536 = 0.621 fm (carrier rms read as the proton radius):
  g_A 1.377 -> 1.282 (point, cutoff) / 1.289 (cells); measured 1.2754.
  Delta - N from the cloud: 83 / 89 MeV, about a third of the measured 293 MeV.
With the Delta 310.6 MeV above N in the intermediate states (9/2 lines, HadronsSubstrate.SpinFlip.delta_minus_nucleon; cells):
  a = 0.621 fm: g_A 1.259;  a = 0.761 fm (radius read relative to the centre of mass,
  r_p = sqrt(2/3) rms): g_A 1.304. The cloud's own N-Delta step falls to about 0-20 MeV (the
  Delta's N-pi channel, principal value).
The charge radius fixes a. The measured r_p is the charge radius of the whole composite about its
centre of mass: the core (three carriers, rms about the c.m. = sqrt(2/3) x 1.3536 a) plus the charged
pion cloud (its weight and p-wave radius from the same vertex; total charge checked = 1). Solving
r_ch(a) = 0.841 fm gives a = 0.692 fm, cloud probability 0.21, and g_A = 1.284 (non-degenerate
intermediates; measured 1.2754, +0.8%). (Reading r_p as one carrier's rms instead, a = 0.563 fm and
g_A = 1.229; that is not the observable.)
So the cloud sets g_A at 1.26-1.30 (measured 1.2754) across these readings, 1.284 at the observable one; N-Delta is nearly all
the contact spin-spin term, which at first order leaves g_A unchanged with positive-energy
intermediates (tools/three_carrier_contact.py). Open: how r_p fixes a (the cloud's own share of the
charge radius, the centre-of-mass reading); first order only (c ~ 0.1-0.2).

Usage: python3 tools/carrier_pion_cloud.py   (needs numpy, scipy)
"""
import math
import numpy as np, itertools
from scipy.integrate import quad
I=1j
beta=np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]],complex)
gam=np.diag([1,1,-1,-1]).astype(complex)
al=[np.array([[0,1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,-1,0]],complex),
    np.array([[0,-I,0,0],[I,0,0,0],[0,0,0,I],[0,0,-I,0]],complex),
    np.diag([1,-1,-1,1]).astype(complex)]
Sz4=-I*al[0]@al[1]
def bd(A): Z=np.zeros((8,8),complex); Z[:4,:4]=A; Z[4:,4:]=A; return Z
hop=-beta@(np.eye(4)+gam)/2; back=-beta@(np.eye(4)-gam)/2
H0=np.block([[3*beta,hop],[back,3*beta]])
c=[bd(beta/2+I*a/2) for a in al]
def N(n,j):
  sites=list(itertools.product(range(n),repeat=3)); idx={x:i for i,x in enumerate(sites)}
  M=np.zeros((8*len(sites),)*2,complex)
  for x in sites:
    i=idx[x]; y=list(x); y[j]+=1
    if y[j]<n:
      k=idx[tuple(y)]; M[8*k:8*k+8,8*i:8*i+8]+=c[j]; M[8*i:8*i+8,8*k:8*k+8]+=c[j].conj().T
  return M,sites
import math
import numpy as np, itertools
def setup(n):
  Ms=[N(n,j) for j in range(3)]; sites=Ms[0][1]; V=len(sites)
  H=np.kron(np.eye(V),H0)-sum(M for M,_ in Ms)
  w,U=np.linalg.eigh(H); pos=np.where(w>1e-9)[0]; e0=w[pos].min(); sel=np.where(np.isclose(w,e0,atol=1e-7))[0]
  Sz=np.kron(np.eye(V),bd(Sz4)); S=U[:,sel].conj().T@Sz@U[:,sel]; ev,R=np.linalg.eigh((S+S.conj().T)/2)
  g=U[:,sel]@R[:,::-1]       # columns: spin up, spin down
  return H,w,U,sel,e0,g,V,Sz
def run(n,include_neg=True):
  H,w,U,sel,e0,g,V,Sz=setup(n)
  others=[k for k in range(len(w)) if k not in sel and (include_neg or w[k]>0)]
  G=(U[:,others]/(e0-w[others]))@U[:,others].conj().T
  al8=[bd(a) for a in al]
  m=np.zeros((V,3,2,2),complex); t=np.zeros((V,3,2,2),complex)
  for x in range(V):
    for a in range(3):
      M=np.zeros((8*V,8*V),complex); M[8*x:8*x+8,8*x:8*x+8]=al8[a]
      Mg=M@g
      m[x,a]=g.conj().T@Mg
      t[x,a]=g.conj().T@(Sz@(G@Mg))
  P=sum(np.kron(m[x,a],m[x,a]) for x in range(V) for a in range(3))   # pair energy op (spin⊗spin), kappa=1
  T=sum(np.kron(t[x,a],m[x,a]) for x in range(V) for a in range(3))   # first carrier: Sz G M ; second: M
  return e0,P,T,g,Sz
# three-quark spin-flavor space: each carrier (spin s, flavor f); basis index s*2+f ; f: 0=u,1=d
def op1(A,k):  # A acts on carrier k's (spin,flavor) 4-dim
  mats=[np.eye(4)]*3; mats[k]=A; return np.kron(np.kron(mats[0],mats[1]),mats[2])
def op2spin(P,k,l): # P acts on spins of carriers k,l (4x4 in s_k⊗s_l), identity on flavors
  # build in full 64-dim
  D=np.zeros((64,64),complex)
  for i in range(64):
    for j in range(64):
      a=np.base_repr(i,4).zfill(3); b=np.base_repr(j,4).zfill(3)
      qi=[int(c) for c in a]; qj=[int(c) for c in b]
      if any(qi[r]!=qj[r] for r in range(3) if r not in (k,l)): continue
      if qi[k]%2!=qj[k]%2 or qi[l]%2!=qj[l]%2: continue  # flavor conserved
      si=(qi[k]//2)*2+(qi[l]//2); sj=(qj[k]//2)*2+(qj[l]//2)
      D[i,j]=P[si,sj]
  return D
sz=np.diag([1,-1]); t3=np.diag([1,-1])
Sz1=np.kron(sz,np.eye(2)); T3=np.kron(np.eye(2),t3)
Sym=sum(np.eye(64)[[int(''.join(str(c) for c in p),4) for p in [[q[pp] for pp in perm] for q in [list(map(int,np.base_repr(i,4).zfill(3))) for i in range(64)]]]] for perm in itertools.permutations(range(3)))/6
def states():
  # symmetric spin-flavor states; total Sz=+1/2, charge: proton (uud) ; find N (S=1/2) and Delta (S=3/2)
  sx=np.array([[0,1],[1,0]]); sy=np.array([[0,-1j],[1j,0]])
  S=[sum(op1(np.kron(s/2,np.eye(2)),k) for k in range(3)) for s in (sx,sy,sz)]
  S2=sum(a@a for a in S)
  nd=np.array([sum(1 for c in np.base_repr(i,4).zfill(3) if int(c)%2==1) for i in range(64)])
  szv=np.array([sum(0.5 if int(c)//2==0 else -0.5 for c in np.base_repr(i,4).zfill(3)) for i in range(64)])
  mask=(nd==1)&np.isclose(szv,0.5)   # uud, Sz=+1/2
  B=np.eye(64)[:,mask]; Ssym=B.T@Sym@B
  w,v=np.linalg.eigh(Ssym); sym=B@v[:,np.isclose(w,1)]
  s2=sym.conj().T@S2@sym; e,u=np.linalg.eigh(s2); vecs=sym@u
  N=vecs[:,np.isclose(e,0.75)][:,0]; D=vecs[:,np.isclose(e,3.75)][:,0]
  return N,D
hbarc=197.3269804; mpi=139.570411; fpi=130.275/np.sqrt(2)
H,w,U,sel,e0,g,V,Szop=setup(3)
psi=g[:,0]; n=3; sites=list(itertools.product(range(n),repeat=3)); c=np.array([1,1,1])
rho=np.array([np.real(np.vdot(psi[8*i:8*i+8], bd(Sz4)@psi[8*i:8*i+8])) for i in range(V)])
r=np.array([np.linalg.norm(np.array(x)-c) for x in sites])
dens=np.array([np.real(np.vdot(psi[8*i:8*i+8],psi[8*i:8*i+8])) for i in range(V)])
print('sum rho_Sigma',rho.sum(),' rms(density)',np.sqrt(dens@r**2))
def s(k,a):  # k in MeV, a in fm
  x=k*a*r/hbarc; return np.sum(rho*np.where(x>1e-12,np.sin(x)/np.where(x>1e-12,x,1),1))
# spin-flavor: G^{ia} on 64-dim
sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1])
G={(i,a):sum(op1(np.kron(si,ta)/4,k) for k in range(3)) for i,si in enumerate((sx,sy,sz)) for a,ta in enumerate((sx,sy,sz))}
N,D=states()
SG2=sum(G[q]@G[q] for q in G)
print('<SG2> N,D', np.real(N.conj()@SG2@N), np.real(D.conj()@SG2@D))
X=G[(2,2)]; dc=sum(G[q]@(G[q]@X-X@G[q])-(G[q]@X-X@G[q])@G[q] for q in G)
G33=np.real(N.conj()@X@N); DC=np.real(N.conj()@dc@N)
print('<G33>_p',G33,' <sum[G,[G,G33]]>_p',DC)
for a in (0.68,0.65,0.621,0.59,0.56,0.52):
  f=lambda k,p: k**4*s(k,a)**2/(k*k+mpi*mpi)**(p/2)
  I1=quad(lambda k:f(k,2),0,np.pi*hbarc/a,limit=400)[0]/(4*np.pi**2)
  I2=quad(lambda k:f(k,3),0,np.pi*hbarc/a,limit=400)[0]/(4*np.pi**2)
  K=4/(3*fpi**2)*I1; cc=4/(3*fpi**2)*I2
  gA0=4*G33*rho.sum(); gA=gA0*(G33-cc/2*DC)/G33
  print(f"a={a} fm: K={K:.1f} MeV  Delta-N={1.5*K:.1f} MeV (data 293)  c={cc:.3f}  gA {gA0:.3f} -> {gA:.3f} (data 1.2754)")
print('--- smeared cells (each site spread uniformly over its cell), no cutoff')
rng=np.random.default_rng(1); dirs=rng.normal(size=(4000,3)); dirs/=np.linalg.norm(dirs,axis=1)[:,None]
X=np.array(sites)-c
def s2avg(k,a):
  kv=dirs*k*a/hbarc                       # dimensionless k·a
  ph=np.exp(1j*kv@X.T)@rho                # sum_x rho e^{ik x}
  cell=np.prod(np.sinc(kv/(2*np.pi)),axis=1)   # sinc(k_i a/2) with np.sinc(x)=sin(pi x)/(pi x)
  return np.mean(np.abs(ph*cell)**2)
for a in (0.68,0.621,0.56,0.50,0.45):
  ks=np.linspace(0,40*hbarc/a,1600)
  S=np.array([s2avg(k,a) for k in ks])
  om=np.sqrt(ks**2+mpi**2)
  I1=np.trapezoid(ks**4*S/om**2,ks)/(4*np.pi**2); I2=np.trapezoid(ks**4*S/om**3,ks)/(4*np.pi**2)
  K=4/(3*fpi**2)*I1; cc=4/(3*fpi**2)*I2; gA0=4*G33*rho.sum(); gA=gA0*(G33-cc/2*DC)/G33
  print(f"a={a} fm: Delta-N={1.5*K:.1f} MeV  c={cc:.3f}  gA {gA0:.3f} -> {gA:.3f}")

print('--- non-degenerate intermediates (Delta 310.6 MeV above N, derived from 9/2 lines; Delta self-energy as a principal value)')
# symmetric subspace projectors onto N (S=1/2) and Delta (S=3/2) multiplets
sxx=[sx,sy,sz]; Sop=[sum(op1(np.kron(si/2,np.eye(2)),k) for k in range(3)) for si in sxx]; S2=sum(o@o for o in Sop)
w_,v_=np.linalg.eigh(Sym); symB=v_[:,np.isclose(w_,1)]
s2=symB.conj().T@S2@symB; e_,u_=np.linalg.eigh(s2); vecs=symB@u_
PN=vecs[:,np.isclose(e_,0.75)]; PN=PN@PN.conj().T; PD=vecs[:,np.isclose(e_,3.75)]; PD=PD@PD.conj().T
print('dims N,D',round(np.trace(PN).real),round(np.trace(PD).real))
Gl=list(G.values()); X=G[(2,2)]
def M(P1,P2,Y,st): return np.real(sum(st.conj()@g1@P1@Y@P2@g1@st for g1 in Gl))
def M2(P1,st): return np.real(sum(st.conj()@g1@P1@g1@st for g1 in Gl))
dND=4.5*math.pi*43*0.51099895
rng=np.random.default_rng(1); dirs=rng.normal(size=(3000,3)); dirs/=np.linalg.norm(dirs,axis=1)[:,None]
Xs=np.array(sites)-c
def s2avg(k,a):
  kv=dirs*k*a/hbarc; ph=np.exp(1j*kv@Xs.T)@rho; cell=np.prod(np.sinc(kv/(2*np.pi)),axis=1)
  return np.mean(np.abs(ph*cell)**2)
kap=4/(3*fpi**2); g0=4*G33*rho.sum()
for a in (0.621,0.68,0.761):
  ks=np.linspace(1e-3,40*hbarc/a,1600); S=np.array([s2avg(k,a) for k in ks]); om=np.sqrt(ks**2+mpi**2)
  def J(*ds):
    den=om.copy()
    for d in ds: den=den*(om+d)
    return np.trapezoid(ks**4*S/den,ks)/(4*np.pi**2)
  def Jpv(d):  # principal value for om+d crossing zero
    den=om*(om+d); m=np.abs(om+d)>3; return np.trapezoid(np.where(m,ks**4*S/np.where(m,den,1),0),ks)/(4*np.pi**2)
  # degenerate
  SigN0=-kap*(M2(PN,N)+M2(PD,N))*J(0); SigD0=-kap*(M2(PN,D)+M2(PD,D))*J(0)
  # nondegenerate
  SigN=-kap*(M2(PN,N)*J(0)+M2(PD,N)*J(dND)); SigD=-kap*(M2(PD,D)*J(0)+M2(PN,D)*Jpv(-dND))
  X0=np.real(N.conj()@X@N)
  ds={'N':0.0,'D':dND}; Ps={'N':PN,'D':PD}
  vert=sum(M(Ps[b1],Ps[b2],X,N)*J(ds[b1],ds[b2]) for b1 in Ps for b2 in Ps)
  zt=X0*sum(M2(Ps[b],N)*J(ds[b],ds[b]) for b in Ps)
  gA=g0*(X0+kap*(vert-zt))/X0
  vertd=sum(M(Ps[b1],Ps[b2],X,N) for b1 in Ps for b2 in Ps)*J(0,0); ztd=X0*sum(M2(Ps[b],N) for b in Ps)*J(0,0)
  gAd=g0*(X0+kap*(vertd-ztd))/X0
  print(f"a={a}: degenerate  D-N={SigD0-SigN0:.1f} gA={gAd:.3f} | nondegenerate D-N={SigD-SigN:.1f} (N shift {SigN:.0f}) gA={gA:.3f}")

print('--- charge radius of the dressed proton fixes the spacing')
# isospin: flavor index f: 0=u,1=d ; quark charge Q = 1/6 + t3/2
Qq=np.diag([2/3,-1/3]); Qb=sum(op1(np.kron(np.eye(2),Qq),k) for k in range(3))
print('<Q>_p bare',np.real(N.conj()@Qb@N))
Gi={(i,a):G[(i,a)] for i in range(3) for a in range(3)}
eps=lambda a,b: {(0,1):1,(1,0):-1}.get((a,b),0)
def comp_weights(Pb,dB,ks,S,om):
  # pion amplitude with spatial i, isospin a: G^{ia}|N>, energy denominator (om+dB)
  w=np.trapezoid(ks**4*S/(om*(om+dB)**2),ks)/(4*np.pi**2)   # norm weight per unit spin-flavor
  P=sum(np.real(N.conj()@G[(i,a)]@Pb@G[(i,a)]@N) for i in range(3) for a in range(3))*kap*w
  QB=sum(np.real(N.conj()@G[(i,a)]@Pb@Qb@Pb@G[(i,a)]@N) for i in range(3) for a in range(3))*kap*w
  Qpi=-sum(np.real(N.conj()@G[(i,a)]@Pb@G[(i,b)]@N*1j*eps(a,b)) for i in range(3) for a in range(3) for b in range(3))*kap*w
  return P,QB,Qpi
def rpi2(ks,S,om,dB,a):
  f=ks*np.sqrt(S)/np.sqrt(om)/(om+dB)        # radial p-wave amplitude in k
  fp=np.gradient(f,ks)
  num=np.trapezoid(ks**2*(fp**2+2*f**2/ks**2),ks); den=np.trapezoid(ks**2*f**2,ks)
  return num/den*hbarc**2   # fm^2
def analyse(a,cm=True):
  ks=np.linspace(1e-2,40*hbarc/a,2400); S=np.array([s2avg(k,a) for k in ks]); om=np.sqrt(ks**2+mpi**2)
  rc2=(2/3 if cm else 1)*(1.3536*a)**2
  tot=0; P=0; Qcheck=0
  for Pb,dB in ((PN,0.0),(PD,dND)):
    p,qb,qpi=comp_weights(Pb,dB,ks,S,om); r2=rpi2(ks,S,om,dB,a)
    P+=p; Qcheck+=qb+qpi
    tot+= qb*rc2 + qpi*r2
    last=(qpi,r2)
  Z=1-P; r2ch=Z*rc2+tot      # bare proton charge 1 at the core
  return np.sqrt(r2ch),P,Z+Qcheck
for a in (0.45,0.5,0.55,0.6,0.621,0.65,0.7,0.761):
  r,P,qt=analyse(a)
  print(f"a={a}: r_ch={r:.3f} fm (c.m. core)  P_cloud={P:.3f} charge check={qt:.3f}")

print('--- solve r_ch(a) = 0.841 fm, then g_A (non-degenerate)')
from scipy.optimize import brentq
def gA_of(a):
  ks=np.linspace(1e-3,40*hbarc/a,1600); S=np.array([s2avg(k,a) for k in ks]); om=np.sqrt(ks**2+mpi**2)
  def J(*ds):
    den=om.copy()
    for d in ds: den=den*(om+d)
    return np.trapezoid(ks**4*S/den,ks)/(4*np.pi**2)
  X0=np.real(N.conj()@X@N); ds={'N':0.0,'D':dND}; Ps={'N':PN,'D':PD}
  vert=sum(M(Ps[b1],Ps[b2],X,N)*J(ds[b1],ds[b2]) for b1 in Ps for b2 in Ps)
  zt=X0*sum(M2(Ps[b],N)*J(ds[b],ds[b]) for b in Ps)
  return g0*(X0+kap*(vert-zt))/X0
for cm in (True,False):
  a=brentq(lambda a: analyse(a,cm)[0]-0.841,0.35,1.2,xtol=1e-3)
  r,P,qt=analyse(a,cm)
  print(f"core rms {'about c.m.' if cm else 'per carrier'}: a={a:.3f} fm  P_cloud={P:.3f} charge={qt:.3f}  g_A={gA_of(a):.3f}")
