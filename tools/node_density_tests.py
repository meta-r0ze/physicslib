#!/usr/bin/env python3
"""Grain covariance and forward-order tests; no measured data or selected H."""
import itertools
import numpy as np
rng=np.random.default_rng(43)
def unitary(n):
 q,r=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
 return q@np.diag(np.diag(r)/abs(np.diag(r)))
def rho(v): return np.outer(v,v.conj())
def rays(V): return np.stack([rho(V[:,j]) for j in range(3)])
for _ in range(40):
 U=unitary(3); v=rng.normal(size=3)+1j*rng.normal(size=3);v/=np.linalg.norm(v)
 assert np.allclose(rho(U@v),U@rho(v)@U.conj().T)
 assert np.allclose(rho(np.exp(0.7j)*v),rho(v))
 V=unitary(3)
 assert np.allclose(rays(U@V),np.array([U@r@U.conj().T for r in rays(V)]))
 assert np.allclose(abs(V)**2,np.array([rays(V)[j].diagonal().real for j in range(3)]).T)
H=np.array([[1,0,0],[0,1,1],[0,1,-1]],complex);H[1:,1:]/=np.sqrt(2)
V=np.diag([1,1,-1])@H
assert np.allclose(abs(H)**2,abs(V)**2)
assert not np.allclose(abs(H@H)**2,abs(H@V)**2)
# Three independent scalar amplitudes: rho is closed under the diagonal local phases.
lam=np.exp(1j*rng.normal(size=3));lam[0]=1
v=rng.normal(size=3)+1j*rng.normal(size=3)
assert np.allclose(rho(lam*v),np.diag(lam)@rho(v)@np.diag(lam).conj().T)
# Three independent qutrit services do NOT generally close on diagonal-picked amplitudes.
a=1/np.sqrt(2);X=np.eye(3,dtype=complex);Y=X.copy();X[:,0]=[a,a,0];Y[:,0]=[a,-a,0]
S=np.array([[0,1,0],[1,0,0],[0,0,1]],complex)
assert np.allclose(rho(np.diag(X)),rho(np.diag(Y)))
X[:,0]=S@X[:,0];Y[:,0]=S@Y[:,0]
assert not np.allclose(rho(np.diag(X)),rho(np.diag(Y)))
# A fixed one-class reference restricts the admitted family. Cross-block coherence
# is invisible to all its future Born probes, so full rho need not be minimal.
r=0; ix=[1,2]
v=np.array([1,1,1j],complex)/np.sqrt(3); w=v.copy();w[r]*=-1
assert not np.allclose(rho(v),rho(w))
for _ in range(40):
 U=np.eye(3,dtype=complex);U[np.ix_(ix,ix)]=unitary(2)
 assert np.allclose(abs(U@v)**2,abs(U@w)**2)
 assert np.allclose(rho((U@v)[ix]),U[np.ix_(ix,ix)]@rho(v[ix])@U[np.ix_(ix,ix)].conj().T)
orders=[p for p in itertools.permutations(range(3)) if p.index(2)<p.index(0)]
A=[]
for r in range(3):
 U=np.eye(3,dtype=complex);ix=[i for i in range(3) if i!=r];U[np.ix_(ix,ix)]=unitary(2);A.append(U)
def cumulative(order,ops):
 V=np.eye(3,dtype=complex)
 for r in order: V=ops[r]@V
 return rays(V)
# Isolated service updates commute; generic different-reference passages do not.
S0=np.eye(9,dtype=complex);S1=S0.copy()
S0[:3,:3]=unitary(3);S1[3:6,3:6]=unitary(3)
assert np.allclose(S0@S1,S1@S0)
assert not np.allclose(A[0]@A[1],A[1]@A[0])
R=[cumulative(p,A) for p in orders]
assert all(not np.allclose(R[i],R[j]) for i in range(3) for j in range(i))
assert all(np.allclose(cumulative(p,[np.eye(3)]*3),rays(np.eye(3))) for p in orders)
print('PASS: density/column covariance; Born failure; scalar-local instance; qutrit assembly failure; fixed-reference smaller grain')
print('Forward reference orders:',orders,'generic records differ; identity records coincide')
