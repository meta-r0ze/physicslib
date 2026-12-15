"""Diagnostic controls. CKM appears only in the inverse test at the end."""
from itertools import permutations, combinations, product
from math import pi, sqrt, acos, sin
import numpy as np

T = np.array([[1,1,1,-1],[1,1,-1,1],[1,-1,1,1],[1,-1,-1,-1]])
order = (1,0,2)
pairs = list(combinations(range(3), 2))


def coord(p, active, axis, sign):
    v = 2*np.eye(4, dtype=int)[axis]*(-1)**(sign+(axis != 0)+(active and axis == 3))
    for _ in range(p+active):
        assert np.all(T@v % 2 == 0)
        v = T@v//2
    return v


def cls(v):
    assert v@v == 4
    return 0 if not any(v%2) else 1 if sum(v)%4 == 0 else 2


def channels():
    # H2/H4. Enumerate both banks and all channel labels.
    bank = {}
    for b in (False, True):
        bank[b] = []
        for p in order:
            classes = {cls(coord(p,b,i,s)) for i,s in product(range(4),range(2))}
            assert len(classes) == 1
            bank[b].append(classes.pop())
    omitted = [3-a-b for a,b in zip(bank[True],bank[False])]
    print("active/static/omitted",bank[True],bank[False],omitted)
    assert omitted == [0,2,1] and bank[True] == [2,1,0]
    for row in (omitted,bank[True],bank[False]):
        print("12,13,23 transfer classes", [3-row[i]-row[j] for i,j in pairs])
    # Native classes encoded by three distinct nonzero two-bit words.
    key = (2,3,1)
    a,b = key[bank[True][0]], key[bank[False][0]]
    x,y = key[bank[True][1]], key[bank[False][1]]
    assert (a^x,b^y,a^b^x^y) == (key[0],key[2],key[1])
    assert all((a^key[0]^g,b^g) != (x,y) for g in range(4))
    assert (a^key[1]^key[2], b^key[2]) == (x,y)
    for perm in permutations(range(3)):
        m = np.eye(3)[:,perm]
        assert np.array_equal(m.T@m, np.eye(3)) and np.all(m*(1-m)==0)
    # H1. Directed weak current, pairs of active states within each copy.
    for p,i in product(order,range(4)):
        assert np.array_equal(coord(p,1,i,0),-coord(p,1,i,1))
    for flip in (0,1):
        costs = []
        for i in range(1,4):
            v = coord(0,1,i,flip)-coord(1,1,i,0)
            costs.append(v@v)
        print("12 displacement norms squared, sign flip",flip,costs)
        assert costs == ([4,4,12] if not flip else [12,12,4])
    # Reference-free label 0 has class 1 on its plus wall and 2 on its minus wall.
    assert len({(c==0,c==(0+1)%3) for c in range(3)}) == 3
    assert len({c==0 for c in range(3)}) == 2
    assert pi/14 != sin(pi/14)
    print("tier distances", [[t[j]-t[i] for i,j in pairs] for t in ((0,1,2),(0,2,3))])


def gram(m):
    return m@m.conj().T


def cycle(h):
    return h[1,0]*h[2,1]*h[0,2]


def wire(d,k,q):
    return np.diag(d)@(-np.eye(3)+np.roll(np.diag(k),1,axis=0))@np.diag(q)


def operators():
    # H3, H6. Right unitary freedom, rotation of a common left frame.
    d,k,q = np.array([2.,1.,3.]),np.array([1j,-1j,1]),np.ones(3)
    m = wire(d,k,q)
    r = np.eye(3)[:,order]
    assert np.array_equal(gram(m@r),gram(m))
    assert not np.array_equal(m.conj().T@m,(m@r).conj().T@(m@r))
    h = gram(m)
    z0 = np.linalg.eigh(h)[1][:,0]
    assert np.allclose(-np.conj(z0/np.roll(z0,-1)),m[[1,2,0],[0,1,2]]/m.diagonal())
    assert cycle(h).real < 0 and cycle(h).imag == 0
    a = np.array([2.,4.,1.])
    shifted = k*a/np.roll(a,-1)
    assert np.array_equal(m,wire(d*a,shifted,q/a))
    assert np.prod(shifted) == np.prod(k) == 1
    print("same M, two k/delta", -k,-shifted)
    for u in (m,wire(d,np.ones(3),q)):
        g = gram(u)
        comm = g@h-h@g
        print("commutator rank, Im det",np.linalg.matrix_rank(comm),np.linalg.det(comm).imag)
    # Passive trace over a retained record versus a common final record.
    paths = np.array([[1,0],[0,1]])
    assert gram(paths)[0,1]==0 and gram(np.ones((2,1)))[0,1]==1


def inverse():
    # H5. Existing Flavor.CKM and Impedance.geometricIndex_exact, comparison only.
    z = 43*pi+2-1/167-2/43+334/(32**3*5*172)+1/(31*6*43**2)
    a,b,v = pi/14,1/(2*z+pi),(pi+2)/(z-4*pi)
    c,e = sqrt(1-a*a),sqrt(1-b*b)
    s = v/e
    f = sqrt(1-s*s)
    phase = np.exp(1j*acos(b/(a*v)))
    V = np.array([[c*e,a*e,b*phase.conjugate()],
                  [-a*f-c*s*b*phase,c*f-a*s*b*phase,v],
                  [a*s-c*f*b*phase,-c*s-a*f*b*phase,f*e]])
    assert np.allclose(gram(V),np.eye(3))
    J = (V[0,0]*V[1,1]*(V[0,1]*V[1,0]).conjugate()).imag
    # Naive inversion as shifted/direct entries, with all common relabelings.
    for p in permutations(range(3)):
        w = V[np.ix_(p,p)]
        ratio = cycle(w)/np.prod(w.diagonal())
        assert not np.isclose(ratio,-1)
        print("naive product",p,ratio)
    # One aligned sector, other sector reconstructed from its eigenvectors.
    for lam in ([0,1,2],[0,1,4]):
        h = V@np.diag(lam)@V.conj().T
        print("one aligned, imaginary cycle",cycle(h).imag)
        assert np.isclose(abs(cycle(h).imag),abs(J)*lam[2]*(lam[2]-1))
    # Correct stationary inverse. Null-column ratios, with two common frame controls.
    for w in (np.ones(3),np.array([1,2,3])):
        U = np.eye(3)-2*np.outer(w,w)/(w@w)
        D = U@V
        assert np.allclose(U.T@D,V)
        for frame in (U,D):
            z0 = frame[:,0]
            assert np.min(abs(z0)) > 0
            ratios = -np.conj(z0/np.roll(z0,-1))
            assert np.isclose(np.prod(ratios),-1)
            print("null ratios",abs(ratios),"product",np.prod(ratios))
    print("path J",J)


if __name__ == "__main__":
    channels()
    operators()
    inverse()
