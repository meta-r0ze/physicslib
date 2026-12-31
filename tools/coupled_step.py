"""All links over one step of the clock, weak waves: the speed of light and the two rates (src/E8Action/Link/CoupledStep.lean).

Each triangle of D4 once, read at the middles of its links. Coordinates t, x, y, z. The last part checks
E8Transitions.NoTwist.two_waves: the silent links are the edges of a tetrahedron. No measured number goes in. (Codex)

    python3 tools/coupled_step.py
"""
import itertools as it
import numpy as np
def roots(d):
    return [r for r in it.product([-1,0,1],repeat=d) if sum(x*x for x in r)==2]
def setup(d):
    R=roots(d)
    P=np.array(sorted([r for r in R if r>tuple(-np.array(r))]))
    I={tuple(s*r):(i,s) for i,r in enumerate(P) for s in (-1,1)}
    rows=[]
    for a,b in it.permutations(R,2):
        a,b=np.array(a),np.array(b)
        if tuple(-a-b) not in I: continue
        M=np.zeros(len(P)); X=np.zeros((len(P),d)); z=np.zeros(d)
        for r in [a,b,-a-b]:
            i,s=I[tuple(r)]
            M[i]=s; X[i]=z+r/2; z+=r
        rows.append((M,X))
    M,X=map(np.array,zip(*rows))
    def H(q):
        C=M*np.exp(1j*(X@q))/np.sqrt(6)
        assert np.linalg.norm(C@np.sin(P@q/2))<1e-11
        return (C.conj().T@C).real
    print(d,'directions:',len(P),'links and',len(M)//6,'triangles for a place')
    return P,H
P,H=setup(4)
S,G=setup(3)
assert np.array_equal(S,P[:6,1:])
def layer(q,w):
    h=H(np.r_[w,q])
    A=h[:6,:6]; B=h[:6,6:]; D=h[6:,6:]
    K=A-B@np.linalg.pinv(D,rcond=1e-11)@B.T
    assert np.linalg.norm(K@np.sin(S@q/2))<1e-10
    return K
def poles(q):
    K=layer(q,0)
    W=(layer(q,np.pi)-K)/4
    assert np.max(abs(layer(q,1.13)-K-4*np.sin(1.13/2)**2*W))<1e-9
    e,U=np.linalg.eigh(K)
    R=U[:,1:]/np.sqrt(e[1:])
    v=np.linalg.eigvalsh(R.T@W@R)
    return 2*np.arcsinh(.5/np.sqrt(v[v>1e-9][::-1]))
for q in [np.array([1.,0,0]),np.array([1.,.7,.3]),np.array([1.,1.,1.])]:
    p=poles(q)
    if q[1]==0:
        assert np.allclose(p,2*np.arcsinh(np.sin(.5)*np.sqrt(3/(1+2*np.cos(.5)**2))))
    print(q,'poles',p,'speed at .003 q',poles(.003*q)/(.003*np.linalg.norm(q)),
          'silent stiffness',np.linalg.eigvalsh(G(q))[1:3])
u=S[:,1]
assert np.isclose(u@layer(np.zeros(3),np.pi)@u/4,4)
# Edges of 0 and the three positive roots incident on one tetrahedron.
X=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0]])
edges=[]
for r in S:
    i,j=np.argwhere(np.all(X[None,:,:]-X[:,None,:]==r,axis=-1))[0]
    Y=np.zeros((4,4)); Y[i,j]=1; Y[j,i]=-1
    edges.append(Y)
for q in np.random.default_rng(43).normal(size=(20,3)):
    f=X@q/2
    M=np.cos(f[:,None]-f[None,:])
    D=np.array([[np.sum(Y*(M@Z+Z@M))/2 for Z in edges] for Y in edges])
    assert np.allclose(G(q),8*np.eye(6)-2*D)
    l=abs(np.exp(2j*f).sum())
    assert np.allclose(np.linalg.eigvalsh(G(q)),[0,4-l,4-l,4+l,4+l,8])
print("Silent tetrahedron identity checked")
