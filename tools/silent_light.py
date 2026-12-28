"""Light and matter on the twelve silent roots, in one pulse (`E8Transitions.SilentLight`), by number. No measured number goes in.

Units: the price of one hop is 1, and the length is one hop along an axis. m: mass. w: even term over odd term (1 for the link of `E8Action.LocalUnitary`).
Light has the speed a times that of matter, 4 sqrt 2, at long waves.

1. waves: the rates of light on six links with the triangles.
2. pair: two waves of light head on go over to a pair. `smooth`: the same in smooth space. `frame`: a change of frame must give 0.
3. hold: at a = 1, from which momentum a charge gives off light, and from which one wave of light goes over to a pair. Along (1,0,0), (1,1,0), (1,1,1).
4. window: over all momenta on a grid, the least a that holds each charge and the largest a that holds each wave of light.
"""
import itertools
import sys
import numpy as np
R=[np.array(v,float) for v in itertools.product((-1,0,1),repeat=3) if sum(map(abs,v))==2]; P=np.array([r for r in R if tuple(r)>tuple(-r)])
A=np.array([[0,1,1],[1,0,1],[1,1,0.]]); B=np.linalg.inv(A)   # k.a_i = th_i
rh=P/2**.5
def om(k,m,w):
    x=k@P.T; S=2*np.sin(x)@rh; W=m+w*2*(1-np.cos(x)).sum(-1)
    return np.sqrt((S**2).sum(-1)+W**2)
# light: 6 links per place, triangles. link i from x to x+P_i. triangle: r1+r2=r3
def idx(r):
    for i,p in enumerate(P):
        if np.allclose(p,r): return i,1
        if np.allclose(p,-r): return i,-1
tri=[]
for r1,r2 in itertools.permutations(R,2):
    if any(np.allclose(r1+r2,-r) for r in R): tri.append((r1,r2,-(r1+r2)))
# loops through 0: 0->r1->r1+r2->0 ; each oriented triangle counted per base place 3x and 2 orientations
def curl(k):
    M=np.zeros((len(tri),6),complex)
    for t,(a,b,c) in enumerate(tri):
        x=np.zeros(3)
        for r in(a,b,c):
            i,s=idx(r); st=x if s==1 else x+r
            M[t,i]+=s*np.exp(1j*k@st); x=x+r
    return M/6**.5
s0=np.eye(2);X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1.+0j,-1])
al=[np.kron(X,p) for p in(X,Y,Z)]; be=np.kron(Z,s0); v=4*2**.5
def M(r,w): return 1j*sum(r[i]*al[i] for i in range(3))/2**.5-w*be
dirs=[(i,1,P[i]) for i in range(6)]+[(i,-1,-P[i]) for i in range(6)]
def H(k,m,w): return be*(m+12*w)+sum(np.exp(-1j*k@r)*M(r,w) for _,_,r in dirs)
def V1(k,K,e,w): return sum(1j*M(r,w)*(e[i]*np.exp(-1j*(k+K)@r) if s==1 else -e[i]*np.exp(-1j*k@r)) for i,s,r in dirs)
def V2(k,Q,e,f,w): return -sum(M(r,w)*e[i]*f[i]*(np.exp(-1j*(k+Q)@r) if s==1 else np.exp(-1j*k@r)) for i,s,r in dirs)
def modes(K):
    C=curl(K); e,u=np.linalg.eigh(C.conj().T@C); return np.sqrt(abs(e[1:3])),u[:,1:3].T
def T(k,K1,K2,O1,O2,e1,e2,m,w):
    E,u=np.linalg.eigh(H(k,m,w)); Q=K1+K2; F,g=np.linalg.eigh(H(k+Q,m,w)); I=np.eye(4)
    A=V2(k,Q,e1,e2,w)
    for Ka,Kb,O,a,b in((K1,K2,O1,e1,e2),(K2,K1,O2,e2,e1)): A=A+V1(k+Ka,Kb,b,w)@np.linalg.solve((E[0]+O)*I-H(k+Ka,m,w),V1(k,Ka,a,w))
    return g[:,2:].conj().T@A@u[:,:2],E,F
def cont(k,K,O,e1,e2,m):   # Dirac: speed v, coupling v alpha.a for link field a.r
    h=lambda q: v*sum(q[i]*al[i] for i in range(3))+m*be
    E,u=np.linalg.eigh(h(k)); J=lambda a: -v*sum(a[i]*al[i] for i in range(3)); A=0
    for Ka,a,b in((K,e1,e2),(-K,e2,e1)): A=A+J(b)@np.linalg.solve((E[0]+O)*np.eye(4)-h(k+Ka),J(a))
    return u[:,2:].conj().T@A@u[:,:2]
def curls(K):
    M=np.zeros((len(K),len(tri),6),complex)
    for t,l in enumerate(tri):
        x=np.zeros(3)
        for r in l:
            i,s=idx(r); st=x if s==1 else x+r; M[:,t,i]+=s*np.exp(1j*K@st); x=x+r
    return M/6**.5
def light(K): C=curls(K); return v*2**.5*np.sqrt(abs(np.linalg.eigvalsh(np.einsum('nti,ntj->nij',C.conj(),C))[:,1:3]))

def waves():
    for n in ([1, 0, 0], [1, 1, 0], [1, 1, 1], [.3, .5, .8]):
        n = np.array(n) / np.linalg.norm(n)
        for p in (.05, .5):
            C = curl(p * n); e = np.linalg.eigvalsh(C.conj().T @ C); print(n.round(2), p, "rate over p", (np.sqrt(abs(e[:3])) / p).round(4), "not going to rest", np.sqrt(e[3:]).round(3))

def pair():
    n=np.array([.36,-.8,.48])
    for w in(1.,.7):
      for m in(.05,.5):
        for boost in(.3,1.,3.):
            k=boost*m/v*np.array([.6,.48,.64]); e0=om(k,m,w)
            # head on: find K with light rate = e0 at light speed = matter speed
            lo,hi=0,3.
            for _ in range(60):
                q=(lo+hi)/2; f=modes(q*n)[0].mean()*2**.5
                if v*f<e0: lo=q
                else: hi=q
            K=q*n; O=v*modes(K)[0]*2**.5
            U1=modes(K)[1];U2=modes(-K)[1]; tot=ct=0
            for a in U1:
                for b in U2:
                    A,E,F=T(k,K,-K,e0,e0,a,b,m,w); tot+=(abs(A)**2).sum()
                    L=np.linalg.pinv(P); ct+=(abs(cont(k,K,e0,L@a,L@b,m))**2).sum()
            lam=np.array([np.exp(1j*K@r)-1 for r in P]); K1=K;K2=.4*np.array([.2,.7,-.4]); f=modes(K2)[1][0]
            kf=k+K1+K2; W=om(kf,m,w)+e0; g,_,_=T(k,K1,K2,0.,W,lam,f,m,w)
            print("even",w,"mass",m,"p/m",boost,"size of light wave in hops",round(2*np.pi/q,1),"amplitude",round(tot**.5,4),"smooth",round(ct**.5,4),"frame %.0e"%abs(g).max())

def hold():
    rng = np.random.default_rng(0)
    C=np.concatenate([rng.uniform(-np.pi,np.pi,(9000,3)),rng.normal(size=(9000,3))*.7])
    D={}
    for n in([1,0,0],[1,1,0],[1,1,1]):
        u=np.array(n)/np.linalg.norm(n); line=np.arange(.004,4.4,.004)[:,None]*u; near=np.concatenate([line,line+rng.normal(size=line.shape)*.03*np.linalg.norm(line,axis=1)[:,None]]); K=np.concatenate([near,C]); D[tuple(n)]=(u,K,light(K))
    for w in(1.,.79,.7,.5):
      for m in(.05,.5):
        A=[];B_=[]
        for u,K,L in D.values():
            ok=None
            for p in np.arange(.02,3.2,.02):
                k=p*u
                if (om(k-K,m,w)+L[:,0]-om(k[None],m,w)[0]).min()<-1e-6: ok=round(p,2);break
            A.append(ok); ok=None
            for p in np.arange(.1,3.4,.02):
                q=p*u; l=light(q[None])[0,1]; T=np.concatenate([K,q/2+rng.normal(size=(500,3))*.05,rng.normal(size=(500,3))*.05])
                if (om(T,m,w)+om(q-T,m,w)).min()<l-1e-6: ok=round(p,2);break
            B_.append(ok)
        print("even",w,"mass",m,"| charge gives off light from p =",A,"| one light wave to a pair from K =",B_,flush=True)

def window():
    N=28; g=np.arange(N)*2*np.pi/N; TH=np.stack(np.meshgrid(g,g,g,indexing='ij'),-1).reshape(-1,3); K=TH@B.T   # k = B theta
    c0=np.sqrt(np.linalg.eigvalsh(curl(np.array([.01,0,0])).conj().T@curl(np.array([.01,0,0])))[1])/.01
    v=4*2**.5
    L=np.array([np.sqrt(abs(np.linalg.eigvalsh((lambda C:C.conj().T@C)(curl(k)))[1:3])) for k in K])/c0  # speed one
    # reduce K list by keeping sorted |components| of theta-set via rounded light values
    _,u=np.unique(np.round(np.c_[L,om(K,.3,1.)],7),axis=0,return_index=True); u=[i for i in u if L[i,0]>1e-6]
    print("c0",c0,"K kept",len(u))
    I=np.stack(np.meshgrid(range(N),range(N),range(N),indexing='ij'),-1).reshape(-1,3)
    def table(m,w):
        o=om(K,m,w); O=o.reshape(N,N,N); lo=0;hi=9e9
        for i in u:
            q=O[tuple(((I-I[i])%N).T)]; D=(o-q).max(); Pm=(o+q).min()
            a=D/L[i,0]; b=Pm/L[i,1]
            if a>lo: lo=a; li=i
            if b<hi: hi=b; hi_i=i
        return lo/v,hi/v,TH[li]/np.pi,TH[hi_i]/np.pi
    for w in(1.,.6,.3,.1):
        for m in(.05,.5,2.):
            a=table(m,w); print("even",w,"mass",m,"light/matter speed must be >= %.3f and < %.3f"%a[:2],a[2].round(2),a[3].round(2))

if __name__ == "__main__":
    waves(); pair(); hold()
    if "window" in sys.argv: window()  # some minutes
