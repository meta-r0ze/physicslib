"""One tick as one pulse of one total (`E8Action.OnePulse`), by number. Units: radians per tick. No measured number goes in.

1. light: two waves of light go over to a pair in the pulse `exp(-i (t gram + s hop))`. `ward`: a change of frame does nothing (must be 0).
2. field: the largest mean work of a carrier in a uniform field, for one pulse and for a hop that is forced.
3. turns: a clocked step in two ordered parts leaks whole turns. The share of the way to an even mix, after many ticks.
   A chain of ten two-way records stands in for any system. It is not E8. The share has a part that only goes back and forth.
"""
import numpy as np
from scipy.linalg import expm
ways=[(j,s) for j in range(3) for s in (1,-1)]; jj=np.array([w[0] for w in ways]); ss=np.array([w[1] for w in ways])
gram=np.ones((6,6))+np.eye(6)-np.eye(6)[np.arange(6)^1]
def hop(k):
    S=np.zeros((6,6),complex)
    for b in range(6): S[b^1,b]=np.exp(1j*ss[b]*k[jj[b]])
    return S
def ham(k,t,s): return t*gram+s*hop(k)
# one generator t*gram + s*hop: rest rates sum 6t+s, even s, odd 2t-s ; cone of sum and odd at s=-2t
def cone(k,t,s):
    w,v=np.linalg.eigh(ham(k,t,s)); mid=((6*t+s)+(2*t-s))/2; return w-mid,v
def pol(K):
    d=1-np.exp(-1j*K); P=np.eye(3)-np.outer(d.conj(),d)/np.vdot(d,d).real; return np.linalg.svd(P)[0][:,:2].T
def D(K,e): return np.where(ss>0,1,-np.exp(1j*K[jj]))*e[jj].conj()
def amp(k,K,t,s,Om,a,b):
    """carrier k -> k, taking in light K and -K, each with Om; standing generator, so E0-En and the term of second order in the phase"""
    w0,v0=cone(k,t,s); tot=0
    # hop with phases: S exp(i A): first order  S i A, second order S (-(A A')) for two waves
    for e1 in pol(K):
        for e2 in pol(-K):
            T=0
            for X,Y,Kx in ((D(K,e1),D(-K,e2),K),(D(-K,e2),D(K,e1),-K)):
                k1=k+Kx; w1,v1=cone(k1,t,s); V1=s*hop(k)@np.diag(1j*X); V1f=s*hop(k1)@np.diag(1j*Y)
                # the phase sits on the source port, the momentum after the hop is k+Kx
                V1=s*hop(k1)@np.diag(1j*X); V2=s*hop(k)@np.diag(1j*Y)
                T=T+v0[:,b].conj()@V2@v1@((v1.conj().T@V1@v0[:,a])/(w0[a]+Om-w1))
            T=T+v0[:,b].conj()@(s*hop(k)@np.diag(-D(K,e1)*D(-K,e2)))@v0[:,a]
            tot+=abs(T)**2
    return tot**.5
def light():
    print("light -> pair, one pulse")
    for t,s in ((.05,-.11),(.05,-.09),(.2,-.42)):
        for p in (.02,.05,.2,.5):
            k=p*np.array([.8,.5,.33]); w,v=cone(k,t,s); srt=np.argsort(w); m=abs(4*t+2*s)/2
            # cone branches by overlap with sum+long. odd
            near=[i for i in range(6) if abs(w[i])<abs(3*t)]; b=max(near,key=lambda i:w[i]); a=min(near,key=lambda i:w[i]); gap=w[b]-w[a]; Om=gap/2; vel=abs(s)/3**.5
            n=np.array([.36,-.8,.48]);
            if Om/vel/2>1: print("  p",p,"light too short"); continue
            K=2*np.arcsin(Om/vel/2)*n
            A=amp(k,K,t,s,Om,a,b)
            # Ward check: static lengthwise phase gives nothing
            def ward():
                K1=.3*np.array([.2,.7,-.4]);K2=-K; e2=pol(K2)[0]; kb=k+K1+K2; w0,v0=cone(k,t,s); wb,vb=cone(kb,t,s); W=wb[b]-w0[a]; long=1-np.exp(-1j*K1); T=0
                Dl=np.where(ss>0,1,-np.exp(1j*K1[jj]))*long[jj]; D2=D(K2,e2)
                for X,Kx,O in ((Dl,K1,0.),(D2,K2,W)):
                    Y=D2 if Kx is K1 else Dl; w1,v1=cone(k+Kx,t,s); T=T+vb[:,b].conj()@(s*hop(kb)@np.diag(1j*Y))@v1@((v1.conj().T@(s*hop(k+Kx)@np.diag(1j*X))@v0[:,a])/(w0[a]+O-w1))
                return abs(T+vb[:,b].conj()@(s*hop(kb)@np.diag(-Dl*D2))@v0[:,a])
            print("  t",t,"s",s,"mass",round(m,4),"p",p,"pair rate",round(gap,4),"amplitude",round(A,4),"ward",f"{ward():.1e}")

q=.0529
def run(N,s=.1,t=.05,M=60,T=400):
    # state: displacement x in -M..M (work done q((N+.5) x) relative), two ways (+,-) : coin 2x2 'gram' of one axis: [[2,0],[0,2]] plus mixing via other axes -> use mixer m
    n=2*M+1; H=np.zeros((2*n,2*n),complex); mix=np.array([[0,1],[1,0]])*4*t
    for x in range(n):
        d=x-M; H[2*x:2*x+2,2*x:2*x+2]+=mix+np.eye(2)*q*(N+.5)*d
        if x+1<n: H[2*(x+1)+1,2*x]+=-s; H[2*x,2*(x+1)+1]+=-s
    U=expm(-1j*H); v=np.zeros(2*n,complex); v[2*M]=1; far=0
    F=np.zeros_like(U)  # forced: coin then hop then price
    C=expm(-1j*mix); S=np.zeros_like(U)
    for x in range(n):
        S[2*((x+1)%n)+1,2*x]=1; S[2*((x-1)%n),2*x+1]=1
    F=np.diag(np.exp(-1j*q*(N+.5)*np.repeat(np.arange(n)-M,2)))@S@np.kron(np.eye(n),C)
    X=np.repeat(np.arange(n)-M,2); a=v.copy(); b=v.copy(); ga=gb=0; E=[]
    for i in range(T):
        a=U@a; b=F@b if i<M-2 else b; ga=max(ga,abs(q*(N+.5)*np.sum(abs(a)**2*X))); gb=max(gb,abs(q*(N+.5)*np.sum(abs(b)**2*X))); E.append(np.vdot(a,H@a).real)
    return ga,gb,max(E)-min(E)
def field():
    for N in (0,10,50,200,1000): print("field",N,"largest mean work: one pulse %.4f  forced hop %.3f  | drift of the kept bill %.1e"%run(N))

def turns():
    n=10; X=np.array([[0,1],[1,0]]);Z=np.diag([1.,-1]);I=np.eye(2)
    def op(d):
        M=np.eye(1)
        for i in range(n): M=np.kron(M,d.get(i,I))
        return M
    A=sum(op({i:Z,(i+1)%n:Z}) for i in range(n))+.4*sum(op({i:Z}) for i in range(n))+.3*sum(op({i:Z,(i+2)%n:Z}) for i in range(n))
    B=sum(op({i:X}) for i in range(n)); H=A+B; e,v=np.linalg.eigh(H); g=v[:,0]; width=e[-1]-e[0]; print("width",width)
    for lam in (1.4,1.2,1.,.9,.8,.7,.6,.5,.4,.3):
        U=expm(-1j*lam*A)@expm(-1j*lam*B)
        # long times by repeated squaring, mean total as share of the way to 'even mix'
        r=[]; P=U.copy(); T=1
        for q in range(1,21):
            P=P@P; T*=2
            if q in(4,8,12,16,20): r.append(round(((np.vdot(P@g,H@(P@g)).real-e[0])/(-e[0])),4))
        print("price",lam,"share of the way to an even mix after 2^4,8,12,16,20 ticks",r)

if __name__ == "__main__":
    light(); field(); turns()
