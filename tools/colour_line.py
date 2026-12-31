"""What a line of colour costs on the triangles of D4, a triangle read once (src/E8Action/Link/ColourLine.lean).

1. Ways of a line to go on for one step with two triangles for a link, in four directions.
2. The mean colour u of one triangle, and the first correction (three tetrahedra for each triangle).
3. A check: all links of a small lattice drawn by chance. Mean of a triangle, and of a flat cell of two.
No measured number goes in.

    python3 tools/colour_line.py [seconds for part 3]
"""
import itertools as it, numpy as np, sys
from collections import defaultdict
sil=[r for r in it.product((-1,0,1),repeat=3) if sum(map(abs,r))==2]
unit=[tuple(s*int(i==j) for j in range(3)) for i in range(3) for s in(1,-1)]
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def canon(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
def geod(D):
    # letters usable on shortest closed line with winding D (all shortest words)
    from functools import lru_cache
    n=0; frontier={(0,0,0)}
    while D not in frontier: frontier={add(a,s) for a in frontier for s in sil}; n+=1
    words=[]
    back={D:0}; layers=[{D}]
    for k in range(n): layers.append({sub(a,s) for a in layers[-1] for s in sil})
    def rec(p,w):
        if len(w)==n:
            if p==D: words.append(tuple(w))
            return
        for s in sil:
            q=add(p,s)
            if q in layers[n-len(w)-1]: rec(q,w+[s])
    rec((0,0,0),[])
    return n,words
def strips(w,letters):
    L=len(w); out=defaultdict(int)
    for t0 in unit:
        def rec(i,t,wp):
            # i links of the old line used
            if i==L:
                if t==t0 and len(wp)==L: out[canon(tuple(wp))]+=1
            elif len(wp)<=L:
                q=sub(t,w[i])
                if q in unit: 
                    # advance old, then any number of new links
                    stack(i+1,q,wp)
        def stack(i,t,wp):
            rec(i,t,wp)
            if len(wp)<L:
                for s in letters:
                    q=add(t,s)
                    if q in unit: stack(i,q,wp+[s])
        rec(0,t0,[])
    return out
def growth(D):
    n,words=geod(D); letters=sorted({s for w in words for s in w})
    cl=sorted({canon(w) for w in words}); I={c:i for i,c in enumerate(cl)}
    M=np.zeros((len(cl),)*2)
    for c in cl:
        for d,k in strips(c,letters).items():
            if d in I: M[I[c],I[d]]+=k
    e=max(abs(np.linalg.eigvals(M)))
    return n,len(cl),e
def run(d,ks):
    p=None
    for k in ks:
        D=tuple(k*x for x in d); n,c,e=growth(D)
        s=''
        if p: s='growth per link %.4f'%((e/p[1])**(1/(n-p[0])))
        print(D,'links',n,'shapes',c,'ways %.4f'%e,s,flush=True); p=(n,e)
run((1,1,0),[1,2,3,4]); run((2,0,0),[1,2,3,4]); run((2,2,2),[1,2]); run((2,1,1),[1,2,3,4])
# mean of one triangle, by the measure of SU(3)
n=400; z1=2*np.pi*np.arange(n)/n; Q1,Q2=np.meshgrid(z1,z1); z=[np.exp(1j*Q1),np.exp(1j*Q2),np.exp(-1j*(Q1+Q2))]
W=abs((z[0]-z[1])*(z[1]-z[2])*(z[2]-z[0]))**2*np.exp(.5*sum(z).real); u=(W*sum(z).real).sum()/W.sum()/3
print('u',u,' with tetrahedra',u*(1+3*u*u),' u^2 with tetrahedra',u*u*(1+6*u*u),' rate for a link',-2*np.log(u),-2*np.log(u*(1+3*u*u)))
import time
w=.5; N=4; rng=np.random.default_rng(1); sweeps=10**6; seconds=float(sys.argv[1]) if len(sys.argv)>1 else 120
print('all links drawn by chance, D4 lattice of 128 places:')
R=[np.array(r) for r in it.product((-1,0,1),repeat=4) if sum(x*x for x in r)==2]
P=[r for r in R if tuple(r)>tuple(-r)]; I={}
for i,r in enumerate(P): I[tuple(r)]=(i,1); I[tuple(-r)]=(i,-1)
X=np.array([x for x in it.product(range(N),repeat=4) if sum(x)%2==0]); V=len(X); J={tuple(x):i for i,x in enumerate(X)}
sh={tuple(r):np.array([J[tuple(y)] for y in (X+r)%N]) for r in R}
U=np.tile(np.eye(3,dtype=complex),(12,V,1,1))
def dag(a): return np.conj(np.swapaxes(a,-1,-2))
def link(r,s=None):
    i,e=I[tuple(r)]
    a=U[i] if e==1 else dag(U[i][sh[tuple(r)]])
    return a if s is None else a[s]
def haar(n):
    z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)); q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]
    return q*(np.linalg.det(q)**(-1/3))[:,None,None]
apex={i:[a for a in R if np.dot(a,r)==1] for i,r in enumerate(P)}
assert all(len(v)==8 for v in apex.values())
def sweep():
    for i,r in enumerate(P):
        S=0
        for a in apex[i]: # x -> x+r -> x+a -> x
            S=S+link(a-r,sh[tuple(r)])@link(-a,sh[tuple(a)])
        for _ in range(4):
            Y=haar(V); d=np.einsum('nij,nji->n',Y-U[i],S).real*w
            k=rng.random(V)<np.exp(np.minimum(d,0)); U[i][k]=Y[k]
tris=[(a,b) for a in R for b in R if np.dot(a,b)==1]
def measure():
    t=0;c=0
    for a,b in tris: # 0->a->b->0
        t+=np.einsum('nij,nji->n',link(a)@link(b-a,sh[tuple(a)]),link(-b,sh[tuple(b)])).real.mean()
    t/=3*len(tris)
    n=0
    for a in R:
        for b in R:
            if np.dot(a,b)==-1 : # flat rhombus 0,a,a+b,b : two triangles, short diagonal a+b
                s=a+b
                c+=np.einsum('nij,nji->n',link(a)@link(b,sh[tuple(a)]),link(-a,sh[tuple(s)])@link(-b,sh[tuple(b)])).real.mean(); n+=1
    return t,c/3/n
for i in range(12): U[i]=haar(V)
out=[]
t0=time.time()
for k in range(sweeps):
    sweep()
    if k>=200 : out.append(measure())
    if time.time()-t0>seconds: break
o=np.array(out); b=10; m=o[:len(o)//b*b].reshape(-1,b,2).mean(1); print('w',w,'n',len(o),'triangle',m[:,0].mean(),'+-',m[:,0].std()/len(m)**.5,'two',m[:,1].mean(),'+-',m[:,1].std()/len(m)**.5)
