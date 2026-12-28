"""The whole-turn slip (E8Transitions.WholeTurnSlip), by number.

Matter: a step of six ways with a unitary coin(u, e, o) (E8Action.PortCoin). The lower waves are taken.
Light: 4 sin^2(W/2) = g size(K), two waves for each K, variance q/(2 sin W). A hop has the phase of its link.
first: the rate of "lower wave to upper wave and one light, with the total 2 pi", for each place and tick, in units of q.
amp: the amplitude in second order for two waves of light, taken in at the total 0 or given off at the total 2 pi, in units of q.
"""
import numpy as np
from scipy.optimize import brentq
ways=[(j,s) for j in range(3) for s in (1,-1)]; jj=np.array([w[0] for w in ways]); ss=np.array([w[1] for w in ways])
def coin(u,e,o):
    C=(u-e)/6*np.ones((6,6),complex)+np.eye(6)*(e+o)/2
    for a in range(6): C[a,a^1]+=(e-o)/2
    return C
def light(K,g,rng):
    size=4*np.sum(np.sin(K/2)**2,1); Om=2*np.arcsin(np.sqrt(np.minimum(g*size/4,1)))
    d=1-np.exp(-1j*K); r=rng.normal(size=K.shape)+1j*rng.normal(size=K.shape); r-=d.conj()*(np.sum(d*r,1)/np.sum(abs(d)**2,1))[:,None]
    e=r/np.linalg.norm(r,axis=1)[:,None]   # random transverse polarisation; average*2 per wave
    D=np.where(ss>0,1,-np.exp(1j*K[:,jj]))*e.conj()[:,jj]; return Om,D
E=lambda t:np.exp(1j*t)
def modes(k,C):
    n=len(k); S=np.zeros((n,6,6),complex)
    for b in range(6): S[:,b^1,b]=np.exp(1j*ss[b]*k[:,jj[b]])
    U=S@C; H=E(.377)*U; H=(H+np.conj(np.swapaxes(H,1,2)))/2; _,v=np.linalg.eigh(H)
    return -np.angle(np.einsum('nia,nij,nja->na',v.conj(),U,v)),v
def first(C,g,N,width,seed,ref=0.,flat=None):
    rng=np.random.default_rng(seed); k=rng.uniform(-np.pi,np.pi,(N,3)); K=rng.uniform(-np.pi,np.pi,(N,3)); O,D=light(K,g,rng)
    wrap=lambda w:(w-ref+np.pi)%(2*np.pi)-np.pi
    wa,va=modes(k,C); wb,vb=modes(k+K,C); wa=wrap(wa); wb=wrap(wb)
    M=np.einsum('nia,ij,nj,jk,nkb->nab',vb.conj(),C.conj().T,D,C,va,optimize=True)
    dE=wa[:,None,:]-wb[:,:,None]-O[:,None,None]; off=abs(dE+2*np.pi)
    w2=abs(M)**2*(2*np.pi)*2/(2*np.sin(O))[:,None,None]*(wa<0)[:,None,:]*(wb>0)[:,:,None]*(off<width/2)/width
    out={'all':w2.sum((1,2)).mean()}
    if flat is not None:
        fa=np.min([abs(wa-f) for f in flat],0)<1e-6; fb=np.min([abs(wb-f) for f in flat],0)<1e-6
        for n,x,y in (('wave>wave',~fa,~fb),('wave>loop',~fa,fb),('loop>wave',fa,~fb),('loop>loop',fa,fb)): out[n]=(w2*x[:,None,:]*y[:,:,None]).sum((1,2)).mean()
    return out
def pol(K):
    d=1-np.exp(-1j*K); P=np.eye(3)-np.outer(d.conj(),d)/np.vdot(d,d).real; u=np.linalg.svd(P)[0][:,:2].T; return [np.where(ss>0,1,-np.exp(1j*K[jj]))*e.conj()[jj] for e in u]
Om=lambda K,g:2*np.arcsin(np.sqrt(g*np.sum(np.sin(K/2)**2)))
def amp(k,K1,K2,C,g,ia,ib,s1=1,s2=1):
    # carrier k -> k+K1+K2, giving off light with energy s*Om (s=-1: taking in, wave -K)
    wa,va=modes(k[None],C); wb,vb=modes((k+K1+K2)[None],C); tot=0
    for D1 in pol(K1):
        for D2 in pol(K2):
            T=0
            for X,Y,Kx,ox in ((D1,D2,K1,s1*Om(K1,g)),(D2,D1,K2,s2*Om(K2,g))):
                wn,vn=modes((k+Kx)[None],C); A=vn[0].conj().T@C.conj().T@np.diag(X)@C@va[0][:,ia]; T=T+vb[0][:,ib].conj()@(C.conj().T@np.diag(Y)@C)@vn[0]@(.5/np.tan((wa[0][ia]-wn[0]-ox)/2)*A)
            tot=tot+np.linalg.norm(T)**2
    return tot**.5
def idx(k,C,mu,up):
    w=modes(k[None],C)[0][0]; om=np.arccos(np.cos(mu)*np.mean(np.cos(k))); return np.where(abs(np.where(up,w-om,w+om))<1e-7)[0]
if __name__=='__main__':
    q=.0529; t0=np.pi/4
    for name,C,g,ref,fl in (("exact walk, mu=.3",coin(E(.3),-E(-.3),-E(-.3)),.32,0,(.3,.3-np.pi)),("same, other sign",coin(E(-.3),-E(.3),-E(.3)),.32,0,(-.3,np.pi-.3)),("exact walk, mu=.03",coin(E(.03),-E(-.03),-E(-.03)),.3332,0,(.03,.03-np.pi)),
       ("pulse t=pi/4+.05",coin(E(-6*(t0+.05)),1,E(-2*(t0+.05))),.33,(6*(t0+.05)+2*(t0+.05)+np.pi)/2,None),("pulse t=.3, sea at sum/even",coin(E(-1.8),1,E(-.6)),.33,.9,None)):
        for wd in (.1,.02):
            r=[first(C,g,150000,wd,s,ref,fl) for s in range(3)]
            print(name,"width",wd,{k:(round(np.mean([x[k] for x in r]),5),round(np.std([x[k] for x in r])/3**.5,5)) for k in r[0]},"per tick",round(np.mean([x['all'] for x in r])*q,6),flush=True)
    for mu,g in ((.3,.32),(.03,.3332)):
        C=coin(E(mu),-E(-mu),-E(-mu)); phm=lambda k:np.arccos(np.cos(mu)*np.mean(np.cos(k)))
        for p in (.05,.2,.6):
            kk=p*np.array([.8,.5,.33]); n=np.array([.36,-.8,.48])
            # two lights head on, +-r n, each with the phase of one half of the pair at rest frame: pair k, -k
            r=brentq(lambda r:Om(r*n,g)-phm(kk),1e-4,2.5); K=r*n
            # C: lower at -> upper at same k: takes in two lights K and -K
            a=idx(kk,C,mu,False);b=idx(kk,C,mu,True); c=np.linalg.norm([amp(kk,K,-K,C,g,i,j,-1,-1) for i in a for j in b])
            # B: twin: lower at k+pi -> upper at k+pi, giving off two lights, total 2 pi
            t=kk+np.pi; a=idx(t,C,mu,False);b=idx(t,C,mu,True); s=np.linalg.norm([amp(t,K,-K,C,g,i,j,1,1) for i in a for j in b])
            print("mu",mu,"p",p,"check phases: pair",round(2*phm(kk),4),"light",round(2*Om(K,g),4),"| slip total/2pi",round((2*phm(t)+2*Om(K,g))/2/np.pi,6),"| amplitude/q: light->pair",round(c,3)," slip",round(s,3), "norm 1/(2 sin W)",round(1/(2*np.sin(Om(K,g))),2))
    # E8's own pulse: the lower and the upper wave of the cone near t = pi/4, and the mirror at k + (pi, pi, pi)
    g=.33
    for dt in (.05,-.05,.01):
        t=np.pi/4+dt; C=coin(E(-6*t),1,E(-2*t)); mid=(8*t+np.pi)/2; wr=lambda x:(x-mid+np.pi)%(2*np.pi)-np.pi
        for p in (.05,.2,.5):
            k=p*np.array([.8,.5,.33]); n=np.array([.36,-.8,.48]); r0=wr(modes(k[None],C)[0][0])
            near=[i for i in np.argsort(r0) if abs(r0[i])<1.2]; a,b=near[0],near[-1]; gap=r0[b]-r0[a]
            K=brentq(lambda r:Om(r*n,g)-gap/2,1e-4,2.8)*n; m0=wr(modes((k+np.pi)[None],C)[0][0]-np.pi); a2,b2=[int(np.argmin(abs(m0-r0[i]))) for i in (b,a)]
            print("pulse t-pi/4",dt,"p",p,"pair phase",round(gap,4),"round cone",round(2*np.sqrt((2*dt)**2+p*p*.9989/3),4),"light->pair",round(amp(k,K,-K,C,g,a,b,-1,-1),3)," slip",round(amp(k+np.pi,K,-K,C,g,a2,b2,1,1),3))
