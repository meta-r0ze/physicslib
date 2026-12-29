"""Checks for E8Transitions.OneShare: the pull on loaded links for two rules, the shared information of the full lower waves of matter
as a distance (Cao, Carroll and Michalakis, arXiv 1606.08444), and the wait of a site in the standard sky. Numerical, no input.
"""
import numpy as np
from scipy.integrate import solve_ivp
from math import pi,sqrt
S=[(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
def alpha(e,c): return e/(8*pi*4*sqrt(2)*c)
# prices c=1, alpha0: e=32 sqrt2 pi alpha, b=sqrt2/(pi alpha)
a0=1/137.036;e=32*sqrt(2)*pi*a0;b=sqrt(2)/(pi*a0)
for f in(1,.9,.5):
    for n,(p,q) in {'site count':(1,3),'pace of a hop':(2,2)}.items():
        print(f,n,"alpha/alpha0",round(alpha(e*f**p,f*f)/a0,4),"light^2/(64 hop^2)",round(e*f**p*b*f**q/(64*f**4),4),"impedance ratio",round(sqrt(e*f**p/(b*f**q))/sqrt(e/b),4))
# shared information in the full lower waves of RootHop matter: |C(r)|^2 along x
def corr(m,n=96):
    k=2*pi*(np.arange(n)+.5)/n   # antiperiodic, avoids k=0
    K=np.meshgrid(k,k,k,indexing='ij')
    V=[np.zeros_like(K[0]) for _ in range(3)];W=np.full_like(K[0],m)
    for r in S:
        ph=sum(x*y for x,y in zip(r,K))
        for j in range(3): V[j]+=r[j]/sqrt(2)*2*np.sin(ph)
        W+=2*(1-np.cos(ph))
    E=np.sqrt(sum(v*v for v in V)+W*W)
    tot=0
    for X in V+[W]:
        g=np.fft.ifftn(X/E/2);tot=tot+np.abs(g)**2
    return tot
for m in(2.,4.):
    I=corr(m);r=np.array([4,6,8,10,12,14]);d=-.5*np.log(I[r,0,0])
    print("mass",m,"depth of shared information",np.round(d,2),"per hop",np.round(np.diff(d)/2,3),"m/sqrt32",round(m/sqrt(32),3))
I=corr(.05);r=np.array([4,8,16,32]);print("light mass",np.round(-.5*np.log(I[r,0,0]),2),"per doubling")
# the wait w=1/f in ticks for the standard sky
Om=.3
s=solve_ivp(lambda t,w:np.sqrt(Om*w**-3+1-Om),(0,30),[1e-3],dense_output=True,rtol=1e-9)
for t in(.05,.2,.6,1.5,3,10,30): w=s.sol(t)[0];print("ticks*H0",t,"wait",round(w,3),"added per tick",round(np.sqrt(Om*w**-3+1-Om),4))
