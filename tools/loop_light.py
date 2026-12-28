"""The shift of the rates of a carrier by its own light, to first order in the unit q of a link.

Matter: the step of six ways with the coin z, -conj z, -conj z (E8Action.Circulation, PortCoin).
Light: the two transverse waves of each momentum K, 4 sin^2(W/2) = g * size(K) (TickLight), in the state with no light.
A hop carries the phase of its link. The phase of a wave has the variance q/(2 sin W).
Second order of a step (kick after free turn): sum |V|^2 cot((E0 - En - W)/2)/2. Lower waves are taken.
Shifts are printed in units of q. The part of the field along K (Coulomb) is the same for each state and left out.
"""
import numpy as np
ways=[(j,s) for j in range(3) for s in (1,-1)]
def U0(k,mu):
    S=np.zeros((6,6),complex)
    for b,(j,s) in enumerate(ways): S[b^1,b]=np.exp(1j*s*k[j])   # hop phase
    z=np.exp(1j*mu); C=(z+z.conjugate())/6*np.ones((6,6))-z.conjugate()*np.eye(6)
    return S@C,C
# 1. random static phases: any rate inside (-mu,mu)?
def static(L,mu,amp,rng,pot=None):
    N=L**3; ix=lambda x:(x[0]%L)*L*L+(x[1]%L)*L+x[2]%L
    ph=np.exp(1j*amp*rng.uniform(-np.pi,np.pi,(N,3)))
    S=np.zeros((6*N,6*N),complex)
    for x in np.ndindex(L,L,L):
        for j in range(3):
            y=list(x);y[j]+=1
            a=6*ix(x)+2*j; b=6*ix(y)+2*j+1
            S[b,a]=ph[ix(x),j]; S[a,b]=ph[ix(x),j].conjugate()
    _,C=U0([0,0,0],mu); U=S@np.kron(np.eye(N),C)
    w=-np.angle(np.linalg.eigvals(U)); return np.sort(np.abs(w))[:6], np.sum(np.abs(w-mu)<1e-8)
# 2. self energy, unit q
def eig(k,mu):
    U,C=U0(k,mu); w,v=np.linalg.eig(U)
    # orthonormalise degenerate
    from scipy.linalg import schur
    T,Q=schur(U,output='complex'); return -np.angle(np.diag(T)),Q,C
def veff(k,mu,g,L,shift=0.5):
    w0,Q0,C=eig(k,mu); sel=np.where(np.abs(w0-mu)<1e-6)[0]; up=np.where(w0>mu+1e-6)[0]
    F=Q0[:,sel]; M=np.zeros((len(sel),)*2,complex); W=Q0[:,up]; Mu=np.zeros(len(up),complex)
    n=0
    for K in np.ndindex(L,L,L):
        K=2*np.pi*(np.array(K)+shift)/L
        size=4*np.sum(np.sin(K/2)**2)
        s2=g*size/4
        if s2>=1 or size<1e-12: continue
        Om=2*np.arcsin(np.sqrt(s2))
        d=1-np.exp(-1j*K); P=np.eye(3)-np.outer(d.conj(),d)/np.vdot(d,d).real   # d.eps=0
        u,s,_=np.linalg.svd(P); eps=u[:,:2]
        wn,Qn,_=eig(k-K,mu)
        for e in eps.T:
            # emission of K: phi^dagger part: conj(eps) e^{-iKy}
            D=np.zeros(6,complex)
            for b,(j,sg) in enumerate(ways): D[b]=(1 if sg>0 else -np.exp(1j*K[j]))*e[j].conjugate()
            B=C.conj().T@np.diag(D)@C
            for states,out in ((F,'F'),(W,'W')):
                E0s=[mu] if out=='F' else w0[up]
                A=Qn.conj().T@B@states
                for iE,E0 in enumerate(E0s):
                    occ=wn<0
                    f=np.where(occ,0.5/np.tan((E0-wn+Om)/2),0.5/np.tan((E0-wn-Om)/2))/(2*np.sin(Om))/L**3
                    if out=='F': M+=A.conj().T@(f[:,None]*A)
                    else: Mu[iE]+=np.sum(np.abs(A[:,iE])**2*f)
    return np.linalg.eigvalsh((M+M.conj().T)/2), w0[up], Mu.real
for mu,g,L in ((.03,.3332,6),(.03,.3332,12),(.3,.32,6)):
  ref=veff(np.array([1e-3,2e-3,1.5e-3]),mu,g,L)[0].mean(); lo=(9,);hi=(-9,)
  pts=[np.array(p)*np.pi/4 for p in np.ndindex(5,5,5) if p[0]>=p[1]>=p[2]] if L==6 else [np.pi*np.array(p) for p in ((1,1,0),(1,1,.25),(1,.75,0),(1,.5,0),(1,1,.5))]
  for p in pts:
    p=p+[.003,.005,.004]; l=veff(p,mu,g,L)[0]
    if l[0]<lo[0]: lo=(l[0],np.round(p/np.pi,2))
    if l[-1]>hi[0]: hi=(l[-1],np.round(p/np.pi,2))
  print("mu",mu,"L",L,"rest",ref,"lowest",lo,"highest",hi)
