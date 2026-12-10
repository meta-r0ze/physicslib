#!/usr/bin/env python3
"""Colour-magnetic strength needed for N-Delta on the 3^3 carrier (comparison tool).

Current-current interaction between the three carriers, V = (2/3) 4 pi alpha_s sum_{x,y} G(x-y)
alpha(x).alpha(y) (baryon colour factor 2/3), G the lattice Green's function of -Laplacian on the
infinite cubic lattice; energies in hbar c / a with a = 0.692 fm (tools/carrier_pion_cloud.py).
Result: Delta - N = 63 MeV per unit alpha_s (37 MeV with the on-site term only), so the ~285 MeV
not supplied by the pion cloud needs alpha_s ~ 4.5 at the cube scale (hbar c/a ~ 285 MeV).
Usage: python3 tools/carrier_contact_strength.py   (needs numpy)
"""
import numpy as np, itertools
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
# three-quark spin-flavour space: each carrier (spin s, flavour f); basis index s*2+f ; f: 0=u,1=d
def op1(A,k):  # A acts on carrier k's (spin,flavour) 4-dim
  mats=[np.eye(4)]*3; mats[k]=A; return np.kron(np.kron(mats[0],mats[1]),mats[2])
def op2spin(P,k,l): # P acts on spins of carriers k,l (4x4 in s_k⊗s_l), identity on flavours
  # build in full 64-dim
  D=np.zeros((64,64),complex)
  for i in range(64):
    for j in range(64):
      a=np.base_repr(i,4).zfill(3); b=np.base_repr(j,4).zfill(3)
      qi=[int(c) for c in a]; qj=[int(c) for c in b]
      if any(qi[r]!=qj[r] for r in range(3) if r not in (k,l)): continue
      if qi[k]%2!=qj[k]%2 or qi[l]%2!=qj[l]%2: continue  # flavour conserved
      si=(qi[k]//2)*2+(qi[l]//2); sj=(qj[k]//2)*2+(qj[l]//2)
      D[i,j]=P[si,sj]
  return D
sz=np.diag([1,-1]); t3=np.diag([1,-1])
Sz1=np.kron(sz,np.eye(2)); T3=np.kron(np.eye(2),t3)
Sym=sum(np.eye(64)[[int(''.join(str(c) for c in p),4) for p in [[q[pp] for pp in perm] for q in [list(map(int,np.base_repr(i,4).zfill(3))) for i in range(64)]]]] for perm in itertools.permutations(range(3)))/6
def states():
  # symmetric spin-flavour states; total Sz=+1/2, charge: proton (uud) ; find N (S=1/2) and Delta (S=3/2)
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
# lattice Green's function of -Delta on the infinite cubic lattice, offsets -2..2
L=96; k=2*np.pi*np.arange(L)/L; KX,KY,KZ=np.meshgrid(k,k,k,indexing='ij')
den=2*(3-np.cos(KX)-np.cos(KY)-np.cos(KZ)); den[0,0,0]=np.inf
Gf={}
for d in itertools.product(range(-2,3),repeat=3):
  Gf[d]=np.real(np.mean(np.cos(KX*d[0]+KY*d[1]+KZ*d[2])/den))
print('G(0)',Gf[(0,0,0)],'G(100)',Gf[(1,0,0)])
n=3; H,w,U,sel,e0,g,V,Sz=setup(n); sites=list(itertools.product(range(n),repeat=3))
al8=[bd(a) for a in al]
m=np.zeros((V,3,2,2),complex)
for x in range(V):
  for a in range(3):
    m[x,a]=g[8*x:8*x+8].conj().T@al8[a]@g[8*x:8*x+8]
def pairop(full):
  P=np.zeros((4,4),complex)
  for x in range(V):
    for y in range(V):
      d=tuple(np.array(sites[x])-np.array(sites[y]))
      if not full and d!=(0,0,0): continue
      P+=Gf[d]*sum(np.kron(m[x,a],m[y,a]) for a in range(3))
  return P
Nst,Dst=states(); pairs=[(0,1),(0,2),(1,2)]
hbarc=197.3269804; a=0.692; unit=hbarc/a
for full in (False,True):
  P=pairop(full); E=lambda s: np.real(s.conj()@sum(op2spin(P,k,l) for k,l in pairs)@s)
  per=(E(Dst)-E(Nst))   # per unit (lambda.lambda/4 -> 2/3) * 4 pi alpha_s
  per_as=per*(2/3)*4*np.pi*unit
  print(('full Green' if full else 'on-site only'),f"D-N per alpha_s = {per_as:.1f} MeV  -> alpha_s for 285 MeV: {285/per_as:.2f}")
