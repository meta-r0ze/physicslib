"""Two carriers of opposite charge in closed flows (E8Action.Circulation), to first order in the unit q of a link.

One carrier: the shift by its own light, second order of a step (kick after free turn),
sum |V|^2 cot((E0 - En - W)/2)/2, with 4 sin^2(W/2) = g size(K) (TickLight), variance q/(2 sin W), the lower waves taken.
The part of the field along K (Coulomb) is the same for each state and left out.
Between the two: the pull -q G(r) of the cubic lattice (WholeRate.rest_far). Flows have no current between them, so no light.
On a ring of length L the pull is less by about 0.2257/L. Add this to compare with an open lattice.
All shifts are in units of q, from two carriers at rest with the phase mu each.
"""
import numpy as np
from scipy.linalg import schur, eigh
from scipy.sparse.linalg import eigsh
ways=[(j,s) for j in range(3) for s in (1,-1)]
def parts(ks,mu):
    n=len(ks); S=np.zeros((n,6,6),complex)
    for b,(j,s) in enumerate(ways): S[:,b^1,b]=np.exp(1j*s*ks[:,j])
    z=np.exp(1j*mu); C=(z+z.conjugate())/6*np.ones((6,6))-z.conjugate()*np.eye(6); return S,C
# spectral pieces analytically via projectors: use numpy eig on hermitian combos
def spec(ks,mu):
    S,C=parts(ks,mu); U=S@C; w,v=np.linalg.eig(U); return -np.angle(w),v,np.linalg.inv(v),C
def flat(ks):
    # closed flows: antisymmetric port states with sum zero: null space
    out=[]
    for k in ks:
        A=np.zeros((4,6),complex)
        for j in range(3): A[j,2*j+1]=1; A[j,2*j]=np.exp(1j*k[j])   # S v=-v : v_in = -e^{ik} v_out
        A[3]=1; u,s,vh=np.linalg.svd(A); r=np.sum(s>1e-9); out.append(vh[r:].conj().T)
    return out
def selfen(k,mu,g,Lp):
    G=(np.array(list(np.ndindex(Lp,Lp,Lp)))+.5)*2*np.pi/Lp
    size=4*np.sum(np.sin(G/2)**2,1); Om=2*np.arcsin(np.sqrt(g*size/4))
    wn,V,Vi,C=spec(k+G,mu); f=np.where(wn<0,.5/np.tan((mu-wn+Om[:,None])/2),.5/np.tan((mu-wn-Om[:,None])/2))/(2*np.sin(Om))[:,None]/Lp**3
    Sig=np.einsum('nab,nb,nbc->nac',V,f,Vi)       # function of unitary (normal), basis independent
    d=1-np.exp(-1j*G); P=np.eye(3)-np.einsum('ni,nj->nij',d.conj(),d)/np.sum(abs(d)**2,1)[:,None,None]  # sum eps eps^+
    jj=np.array([j for j,s in ways]); ph=np.array([[1 if s>0 else 0 for j,s in ways]])+np.array([0 if s>0 else 1 for j,s in ways])*(-np.exp(1j*G[:,jj]))
    # D_b = ph_b conj(eps_j); sum_eps D_b conj(D_c) = ph_b conj(ph_c) conj(P)_{jb jc}
    W=np.conj(P)[:,jj][:,:,jj]*ph[:,:,None]*ph.conj()[:,None,:]
    # M = C^+ D^+ C Sig C^+ D C ;  D diag -> elementwise
    T=C@Sig@C.conj().T; M=np.sum(T*np.conj(W),0); return C.conj().T@M@C
def green(L):
    K=np.array(list(np.ndindex(L,L,L)))*2*np.pi/L; s=4*np.sum(np.sin(K/2)**2,1); s[0]=1; g=1/s; g[0]=0; return g
def pair(L,Q,F,SE,sign,light=True):
    idx=np.array(list(np.ndindex(L,L,L))); lk=lambda a:(a%L)@np.array([L*L,L,1]); vk=green(L)/L**3
    N=L**3; q2=lk(np.array(Q)-idx); dims=[F[i].shape[1]*F[q2[i]].shape[1] for i in range(N)]; off=np.r_[0,np.cumsum(dims)]
    A=np.zeros((36,off[-1]),complex); lab=np.zeros(off[-1],int)
    for i in range(N): A[:,off[i]:off[i+1]]=np.kron(F[i],F[q2[i]]); lab[off[i]:off[i+1]]=i
    H=sign*(A.conj().T@A)*vk[lk((idx[lab][:,None]-idx[lab][None]).reshape(-1,3))].reshape(len(lab),-1)
    if light:
        for i in range(N):
            s=slice(off[i],off[i+1]); f1=F[i];f2=F[q2[i]]
            H[s,s]+=np.kron(f1.conj().T@SE[i]@f1,np.eye(f2.shape[1]))+np.kron(np.eye(f1.shape[1]),f2.conj().T@SE[q2[i]]@f2)
    return H,A,lab
if __name__=="__main__":
    mu,g=.03,.3332
    # one carrier: at rest, and at (pi, pi, 0), for finer grids of light
    for Lp in (8,12,16,20):
        for k in ([1e-3,2e-3,1.5e-3],[np.pi,np.pi,.01]):
            f=flat([np.array(k)])[0]; print("light grid",Lp,"k",np.round(k,2),np.linalg.eigvalsh(f.conj().T@selfen(np.array(k),mu,g,Lp)@f).round(4))
    for L in (4,6,8,10):
        idx=np.array(list(np.ndindex(L,L,L))); ks=idx*2*np.pi/L; F=flat(ks); SE=[selfen(k+1e-3*np.array([1,.7,.4]),mu,g,8) for k in ks]
        band=np.concatenate([np.linalg.eigvalsh(F[i].conj().T@SE[i]@F[i]) for i in range(L**3)]); g0=green(L).sum()/L**3
        print("L",L,"G0",round(g0,4),"one-loop band",band.min().round(4),band.max().round(4))
        for Q in ((0,0,0),(L//2,0,0),(L//2,L//2,0),(L//2,)*3,(1,0,0)):
            r=[]
            for light in (False,True):
                H,A,lab=pair(L,Q,F,SE,-1,light); e,v=eigh(H,subset_by_index=[0,2]); r.append(np.round(e,4))
            # size: weight vs distance for lowest
            c=v[:,0]; psi=np.zeros((36,L**3),complex)
            for i in range(L**3): psi[:,i]=A[:,lab==i]@c[lab==i]
            rr=np.fft.fftn(psi.reshape(36,L,L,L),axes=(1,2,3)); p=np.sum(abs(rr)**2,0); p/=p.sum()
            D=np.minimum(idx,L-idx); d2=np.sum(D**2,1).reshape(L,L,L)
            print("  Q",Q,"pull only",r[0],"with light",r[1],"two free",round(2*band.min(),4),"P(r=0)",p[0,0,0].round(3),"P(r<=1)",p[d2<=1].sum().round(3),"P(r2<=3)",p[d2<=3].sum().round(3))
