#!/usr/bin/env python3
"""The axial charge of the nucleon with its whole pion cloud, any number of pions (comparison tool, by number).

The model and all inputs are those of tools/carrier_pion_cloud.py (src/HadronTransitions/PionCloud.lean): three quarks on
the cube, each takes hold of the pion by its spin, 1/(2 f_pi), a gap to the Delta, and a source that stands. There the cloud
is taken to first order. Here the least state is found with up to n pions, in M waves for each of the nine kinds of a pion
around the source. No new input.

Prints g_A, the mean number of pions, the charge radius, and at the end the spacing a that gives r_p = 0.841 fm.

    python3 tools/nucleon_cloud_exact.py [M] [n] [gap in lines]
"""
import sys, io, contextlib, pathlib, itertools, math
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.optimize import brentq
A=sys.argv[1:]; Mr=int(A[0]) if A else 3; nmax=int(A[1]) if len(A)>1 else 3; lines=float(A[2]) if len(A)>2 else 4.5
src=(pathlib.Path(__file__).resolve().parent/'carrier_pion_cloud.py').read_text().split("for a in (0.68,0.65")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
GAP=lines*math.pi*43*0.51099895
rng=np.random.default_rng(1); dirs=rng.normal(size=(3000,3)); dirs/=np.linalg.norm(dirs,axis=1)[:,None]; Xs=np.array(sites)-c
def s2avg(k,a):
  kv=dirs*k*a/hbarc; ph=np.exp(1j*kv@Xs.T)@rho; cell=np.prod(np.sinc(kv/(2*np.pi)),axis=1); return np.mean(np.abs(ph*cell)**2)
kap=8/(3*130.275**2)
# --- twenty states of spin and label, with good S, Sz, Tz
Sop=[sum(op1(np.kron(si/2,np.eye(2)),k) for k in range(3)) for si in (sx,sy,sz)]; Tz=sum(op1(np.kron(np.eye(2),sz/2),k) for k in range(3))
w_,v_=np.linalg.eigh(Sym); B=v_[:,np.isclose(w_,1)]
r_=lambda O:B.conj().T@O@B
K0=r_(sum(o@o for o in Sop))*100+r_(Sop[2])*10+r_(Tz); e_,u_=np.linalg.eigh(K0); Q=B@u_
d_=lambda O:np.real(np.diag(Q.conj().T@O@Q))
S2=d_(sum(o@o for o in Sop)); sz2=np.rint(2*d_(Sop[2])).astype(int); tz2=np.rint(2*d_(Tz)).astype(int); isD=S2>2
Qc=d_(sum(op1(np.kron(np.eye(2),np.diag([2/3,-1/3])),k) for k in range(3)))
def sph(vx,vy,vz): return {1:-(vx+1j*vy)/2**.5,0:vz,-1:(vx-1j*vy)/2**.5}
Gs={}
for a_,t_ in enumerate((sx,sy,sz)):
  s_=sph(G[(0,a_)],G[(1,a_)],G[(2,a_)])
  for m in s_: Gs[(m,a_)]=s_[m]
GG={}
for m in (1,0,-1):
  t_=sph(Gs[(m,0)],Gs[(m,1)],Gs[(m,2)])
  for mu in t_:
    X_=Q.conj().T@t_[mu]@Q; assert abs(X_.imag).max()<1e-9; GG[(m,mu)]=X_.real
G33q=np.real(Q.conj().T@G[(2,2)]@Q)
kinds=list(GG)
# --- basis: quark state and pions, with Jz=1/2 and Tz=1/2
nm=9*Mr
occ=[()]+[o for n_ in range(1,nmax+1) for o in itertools.combinations_with_replacement(range(nm),n_)]
mz=[2*kinds[j//Mr][0] for j in range(nm)]; mt=[2*kinds[j//Mr][1] for j in range(nm)]
byq={}
for i in range(20): byq.setdefault((sz2[i],tz2[i]),[]).append(i)
st=[]; ix={}
for o in occ:
  for i in byq.get((1-sum(mz[j] for j in o),1-sum(mt[j] for j in o)),()): ix[(o,i)]=len(st); st.append((o,i))
D=len(st)
def one(Mat):  # sum over kinds of a^+_n a_m Mat[n,m]
  R,Cc,Va=[],[],[]
  for b,(o,i) in enumerate(st):
    for j in set(o):
      l=list(o); l.remove(j); cj=o.count(j); kd,rd=divmod(j,Mr)
      for n_ in range(Mr):
        if abs(Mat[n_,rd])<1e-14: continue
        jj=kd*Mr+n_; q_=tuple(sorted(l+[jj])); R.append(ix[(q_,i)]); Cc.append(b); Va.append(Mat[n_,rd]*math.sqrt(cj*(l.count(jj)+1)))
  return sp.csr_matrix((Va,(R,Cc)),shape=(D,D))
R,Cc,Va=[],[],[]
for b,(o,i) in enumerate(st):
  if len(o)==nmax: continue
  for kd,(m,mu) in enumerate(kinds):
    jj=kd*Mr; q_=tuple(sorted(o+(jj,))); f_=math.sqrt(o.count(jj)+1)
    g_=GG[(m,mu)].T
    for i2 in np.nonzero(abs(g_[:,i])>1e-12)[0]:
      R.append(ix[(q_,int(i2))]); Cc.append(b); Va.append(g_[i2,i]*f_)
Up=sp.csr_matrix((Va,(R,Cc)),shape=(D,D)); W=Up+Up.T
diagD=np.array([GAP if isD[i] else 0. for o,i in st])
qs=np.array([i for o,i in st]); oid={}; ob=np.array([oid.setdefault(o,len(oid)) for o,i in st])
R,Cc,Va=[],[],[]
for (o,i),b in ix.items():
  for i2 in np.nonzero(abs(G33q[:,i])>1e-12)[0]:
    if (o,int(i2)) in ix: R.append(ix[(o,int(i2))]); Cc.append(b); Va.append(G33q[i2,i])
Ax=sp.csr_matrix((Va,(R,Cc)),shape=(D,D))
Num=np.array([len(o) for o,i in st],float); Qcore=Qc[qs]
charge=[kinds[j//Mr][1] for j in range(nm)]
def oneq(Mat):
  R,Cc,Va=[],[],[]
  for b,(o,i) in enumerate(st):
    for j in set(o):
      if charge[j]==0: continue
      l=list(o); l.remove(j); cj=o.count(j); kd,rd=divmod(j,Mr)
      for n_ in range(Mr):
        jj=kd*Mr+n_; q_=tuple(sorted(l+[jj])); R.append(ix[(q_,i)]); Cc.append(b); Va.append(charge[j]*Mat[n_,rd]*math.sqrt(cj*(l.count(jj)+1)))
  return sp.csr_matrix((Va,(R,Cc)),shape=(D,D))
def solve(a,scale=1.):
  ks=np.linspace(1e-2,40*hbarc/a,1600); dk=ks[1]-ks[0]; S=np.array([s2avg(k,a) for k in ks]); om=np.sqrt(ks**2+mpi**2)
  w=kap*scale/(4*np.pi**2)*ks**4*S/om*dk; V=math.sqrt(w.sum())
  # the first wave is the one that the source takes hold of. The others have the shape of the cloud to first order.
  v=[]
  for y in (np.sqrt(w),np.sqrt(w)/om,np.sqrt(w)/(om+310.6),np.sqrt(w)/om**2,np.sqrt(w)/(om+900),np.sqrt(w)/om**3)[:Mr]:
    for _ in range(2):
      for z in v: y=y-(z@y)*z
    v.append(y/np.linalg.norm(y))
  T=np.array([[(x_*om)@y_ for y_ in v] for x_ in v])
  H=sp.diags(diagD)+one(T)+V*W
  e,x=eigsh(H.tocsr(),k=1,which='SA',tol=1e-9); x=x[:,0]
  f=[z/ks/math.sqrt(dk) for z in v[:Mr]]   # k^2 f^2 dk is normed
  fp=[np.gradient(z,ks) for z in f]
  r2=np.array([[np.sum(ks**2*(fp[i]*fp[j]+2*f[i]*f[j]/ks**2))*dk for j in range(Mr)] for i in range(Mr)])*hbarc**2
  rc2=2/3*(1.3536*a)**2
  ch=(Qcore*x*x).sum()*rc2+x@(oneq(r2)@x); tot=(Qcore*x*x).sum()+x@(oneq(np.eye(Mr))@x)
  return 4*rho.sum()*(x@(Ax@x)), (Num*x*x).sum(), math.sqrt(ch), tot, e[0], x[Num==0]@x[Num==0]
if __name__=='__main__':
  print('M',Mr,'pions up to',nmax,'gap',round(GAP,1),'MeV  states',D,flush=True)
  g1=solve(.692,1e-3); g0_=20/12*rho.sum(); print('first order: g_A',g0_+(g1[0]-g0_)*1e3)
  for a in (.65,.692,.73):
    r=solve(a); print('a %.3f g_A %.4f pions %.3f r_ch %.4f charge %.4f shift %.1f bare %.3f'%((a,)+r),flush=True)
  if len(A)>3:
    a=brentq(lambda a:solve(a)[2]-.841,.5,.9,xtol=2e-4); print('r_p = 0.841 at a %.4f g_A %.4f pions %.3f'%((a,)+solve(a)[:2]))
