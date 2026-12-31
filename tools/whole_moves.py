"""The nucleon as a whole that moves: its inertia from E(P), and its size (src/HadronAction/TODO.md).

Three quarks as in tools/three_quarks.py. The inertia is P^2 / 2 (E(P) - E(0)), at P = 0.3 and 0.6 along an axis.
With no mass of a quark a small lattice gives a kink and no inertia. No bound is certified. N = 8 takes about 5 GB.

    python3 tools/whole_moves.py N price_of_a_link mass_of_a_quark price_of_a_flip_over_pi
"""
import sys, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.sparse.csgraph import shortest_path
from scipy.fft import fftn, ifftn
N=int(sys.argv[1]); s=float(sys.argv[2]); m=float(sys.argv[3]); kpi=float(sys.argv[4])
D=(N,)*3; V=N**3; t=1/(4*np.sqrt(2))
six=np.array([[1,0,0],[0,1,0],[0,0,1],[1,-1,0],[1,0,-1],[0,1,-1]]); B=np.array([[1,1,0],[1,0,1],[0,1,1]])
x=np.indices(D).reshape(3,V).T; idx=lambda z:np.ravel_multi_index(tuple((z%N).T),D)
adj=np.zeros((V,V))
for d in six: adj[np.arange(V),idx(x+d)]=1; adj[idx(x+d),np.arange(V)]=1
dist=shortest_path(adj,directed=False)
links=np.minimum.reduce([dist[j,:,None]+dist[j,None,:]+dist[j,0] for j in range(V)])
def E(u):
    u=u@six.T; p=2*np.sin(u)@(six@B)/np.sqrt(2); return t*np.sqrt((p*p).sum(-1)+(m+2*(1-np.cos(u)).sum(-1))**2)
g=2*np.pi*x/N
C=np.array([[1,-1,0],[1,1,-2]]).T/np.sqrt([2,6])
def solve(P,dim):
    q=B@np.array(P)   # phases along the three primitive links
    e1=E(g+q/3); e3=E(q/3-(g[:,None]+g[None,:]))
    kin=e1[:,None]+e1[None,:]+e3
    A=np.zeros((V,V,dim,dim))
    for i,j,mask in [(0,1,np.eye(V)),(0,2,np.arange(V)[:,None]==0),(1,2,np.arange(V)[None,:]==0)]:
        Q=np.eye(dim)
        if dim==2: Q=Q-np.outer(C[i]-C[j],C[i]-C[j])/2
        A+=mask[:,:,None,None]*Q
    W=s*links[:,:,None,None]*np.eye(dim)+kpi*np.pi*A
    def H(v):
        a=v.reshape(V,V,dim,dim); f=fftn(a.reshape(D+D+(dim,dim)),axes=range(6))*kin.reshape(D+D+(1,1))
        return (ifftn(f,axes=range(6)).reshape(a.shape)+np.einsum('abij,abjk->abik',W,a)).ravel()
    n=V*V*dim*dim; v0=np.zeros((V,V,dim,dim)); v0[0,0]=np.eye(dim)
    e,v=eigsh(LinearOperator((n,n),matvec=H,dtype=complex),v0=v0.ravel()+0j,k=1,which='SA',tol=1e-10)
    pr=(abs(v[:,0].reshape(V,V,dim,dim))**2).sum((2,3))
    c=((x+N//2)%N-N//2)@B; d=((x[:,None]-x[None]+N//2)%N-N//2)@B
    r2=((c**2).sum(-1)[:,None]+(c**2).sum(-1)[None]+(d**2).sum(-1))/9
    return e[0],pr[0,0],(pr*r2).sum()**.5
dims=[1] if kpi==0 else [2,1]
for dim in dims:
    e0,p0,r=solve([0,0,0],dim); h=.3; e1=solve([h,0,0],dim)[0]; h2=.6; e2=solve([h2,0,0],dim)[0]
    M=h*h/2/(e1-e0); M2=h2*h2/2/(e2-e0)
    print(f"s={s} m={m} k={kpi}pi spin={'1/2' if dim==2 else 'alike'} rate={e0:.4f} together={p0:.3f} size={r:.4f} mass={M:.3f},{M2:.3f} mass*size={M*r:.3f}",flush=True)
