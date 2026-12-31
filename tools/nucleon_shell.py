#!/usr/bin/env python3
"""A nucleon with all filled lower waves, as a closed shell (src/HadronAction/VacuumRoom.lean). By number, and no measured number goes in.

One matrix for the waves that are taken. First the vacuum, then one more wave at a place. The bill is that of VacuumRoom, for three colours, and the
price of a line is from tools/link_price.cpp. Each round takes the lowest waves of the total less a number times what is taken: this keeps the taken
waves and lets the bill only go down, so it comes to rest. Prints the rate, what is moved, the square of the size about a fixed place, and the spin.
The place of the whole is fixed here, so the size has the motion of the whole in it. M=0.3 in front gives a quark a hold of its own.
R=2 to 6 in front takes a hop that keeps a turn of the walls, so that its even part is no hold (src/E8Transitions/EvenFalls.lean).

    python3 tools/nucleon_shell.py N n [n ...]       (N = 4 takes seconds, N = 6 minutes)
"""
import os,sys,numpy as np
from scipy.linalg import eigh
N=int(sys.argv[1]); ns=[float(a) for a in sys.argv[2:]]
T={1.0:[4.7,9.4,14.1,18.8],2.0:[2.53,4.4,6.2,8.0],2.1:[2.21,3.9,5.5,7.1],2.15:[2.02,3.6,5.1,6.6],2.2:[1.79,3.05,4.3,5.55],2.25:[1.49,2.45,3.25,4.05],2.3:[1.048,1.53,1.92,2.31]}
six=np.array([[1,0,0],[0,1,0],[0,0,1],[1,-1,0],[1,0,-1],[0,1,-1]]);B=np.array([[1,1,0],[1,0,1],[0,1,1]]);t=1/(4*2**.5)
D=(N,)*3;Vv=N**3;x=np.indices(D).reshape(3,Vv).T;idx=lambda z:np.ravel_multi_index(tuple((z%N).T),D)
from scipy.sparse import csr_matrix; from scipy.sparse.csgraph import shortest_path
nb=np.concatenate([idx(x+e*d) for d in six for e in(1,-1)])
one=shortest_path(csr_matrix((np.ones(12*Vv),(np.tile(np.arange(Vv),12),nb)),shape=(Vv,Vv)),unweighted=True,indices=0).astype(int)
dist=np.array([one[idx(x-x[j])] for j in range(Vv)])
sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1]).astype(complex)
al=[np.kron(np.diag([1,-1]),s) for s in(sx,sy,sz)];be=np.kron(sx,np.eye(2));Sz=np.kron(np.eye(2),sz)
def h0(sh):
    h=np.zeros((Vv,4,Vv,4),complex); I=np.arange(Vv)
    for i in I: h[i,:,i,:]+=12*t*be
    for d in six:
        dr=d@B/2**.5; hop=t*(sum(a*q for a,q in zip(al,dr))/1j-be)   # e^{ik.d}: sin -> 1/(2i), 2*; cos -> -1
        j=idx(x+d); ph=np.exp(2j*np.pi*sh*((x+d)//N).sum(1))
        for i in I:
            h[i,:,j[i],:]+=hop*ph[i]; h[j[i],:,i,:]+=(hop*ph[i]).conj().T
    return h.reshape(4*Vv,4*Vv)
K0=h0(.5);R=float(os.environ.get('R','0'))
if R:  # the sign of the hop, with its hold taken down by R
    E=np.kron(np.eye(Vv),be); wA,vA=eigh(K0-t*R*E); K0=t*R*(E+(vA*np.sign(wA))@vA.conj().T)
def place(z):
    z=z%N; c=np.stack([(z-N*np.array(e))@B for e in np.ndindex(2,2,2)]); return (c**2).sum(-1).min(0)
own=place(x)
for n in ns:
    q=T[n];tab=np.array([0]+q+[q[3]+(q[3]-q[2])*k for k in range(1,60)]);V=np.kron(tab[dist],np.ones((4,4)))
    half=2*Vv
    def en(r): return 3*((K*r.T).sum().real+.5*(V*abs(r)**2).sum())
    c=.5*V.max(); M=float(os.environ.get('M','0')); K=K0+t*M*np.kron(np.eye(Vv),be)
    w,v=eigh(K+.5*np.kron(np.eye(Vv),be)); rv=v[:,:half]@v[:,:half].conj().T
    for it in range(400):
        w,v=eigh(K+V*rv-2*c*rv); r=v[:,:half]@v[:,:half].conj().T; d=abs(r-rv).max(); rv=r
        if d<1e-6:break
    w,v=eigh(K+V*rv);rv=v[:,:half]@v[:,:half].conj().T;ev=en(rv);print('N',N,'n',n,'sea it',it,'gap',w[half]-w[half-1],flush=True)
    # one more, held at a place
    phi=np.zeros(4*Vv,complex);phi[:4]=[1,0,1,0];phi/=np.linalg.norm(phi)
    phi=v[:,half:]@(v[:,half:].conj().T@phi);phi/=np.linalg.norm(phi);rb=rv+np.outer(phi,phi.conj())
    rb=rv+np.outer(phi,phi.conj())
    for it in range(400):
        w,v=eigh(K+V*rb-2*c*rb); r=v[:,:half+1]@v[:,:half+1].conj().T; d=abs(r-rb).max(); rb=r
        if d<1e-5:break
    w,v=eigh(K+V*rb)
    dd=(np.diag(rb)-np.diag(rv)).real.reshape(Vv,4); c=dd.sum(1); s=(dd@np.diag(Sz)).sum().real
    ph=v[:,half].reshape(Vv,4);p=(abs(ph)**2).sum(1)
    Q=rb-rv; print('  moved',(abs(Q)**2).sum(),'M',M);print(f'  it {it} rate {en(rb)-ev:.4f} charge {c.sum():.4f} at one place {c[0]:.3f} r2 {(c*own).sum():.4f} spin {s:.4f}',flush=True)
