"""Exact finite controls for the first two quark families. No angle inputs."""
from itertools import product
from math import pi
from collections import Counter
import numpy as np

T = np.array([[1,1,1,-1],[1,1,-1,1],[1,-1,1,1],[1,-1,-1,-1]])
basis = 2*np.eye(4,dtype=int)


def carrier(x,i):
    if x == 0:
        return (-1)**(i%2)*basis[i//2]
    v = [(-1)**((i>>j)&1) for j in range(3)]
    return np.array(v+[(-1)**(x-1)*np.prod(v)])


def frame(x,i):
    v = carrier(0,i)
    for _ in range(x%3):
        v = T@v//2
    return v


def reflect(v,word):
    for r in word:
        assert r@r == 8 and v@r % 4 == 0
        v = v - (v@r//4)*r
    return v


shift = [np.r_[carrier(x,i),carrier(x,j)] for x,i,j in
         [(1,6,6),(2,6,6),(1,6,1),(2,6,1)]]
weak = [np.r_[basis[i]+s*basis[i+1],np.zeros(4,dtype=int)]
        for i,s in product((0,2),(-1,1))]
classes = {tuple(frame(x,i)): x for x,i in product(range(3),range(8))}
assert len(classes)==24


def packet(g,c,s,a,k):
    return np.r_[frame(g-1,2*(c+1)+s),frame(g-1,a)],frame(g+1,k)


def move_tag(tag,n):
    # Diagonal glued realization on a supplied matching carrier.
    v = reflect(np.r_[tag,tag],shift*n)
    assert np.array_equal(v[:4],v[4:])
    return v[:4]


def decode(live,tag):
    # Active outputs only. Live class 2 implies tag 1, class 1 implies tag 0.
    return move_tag(tag,int(classes[tuple(live[:4])]==2))


def check():
    # Arbitrary weak/glue/vector shifts close on just two possible label sums.
    # Classes 0,1,2 encoded by packetToKey as 2,3,1.
    reached = {(1,3)}
    while True:
        more = {(a^g^v,b^g) for a,b in reached for g,v in product(range(4),(0,2))}
        if more == reached:
            break
        reached |= more
    assert (3,2) not in reached
    # Pure D4 and glued class-0 roots give signed coordinate transpositions.
    # No fixed such word realizes the entire requested transported amplitude bank.
    for g in (0,2):
        source,target = [np.array([packet(x,c,s^t,a,0)[0]
                                  for c,s,a in product(range(3),range(2),range(8))])
                         for t,x in enumerate((g,2-g))]
        assert all(not np.array_equal(target[:,4],sign*source[:,i])
                   for i,sign in product(range(8),(-1,1)))
    counts = Counter()
    visits = Counter()
    for g,c,s,a,k in product((0,2),range(3),range(2),range(8),range(8)):
        live,tag = packet(g,c,s,a,k)
        stay = reflect(live,weak)
        n = {2:1,1:2}[classes[tuple(live[:4])]]
        assert n == {1:1,0:2}[classes[tuple(tag)]]
        out = stay
        path = []
        for r in shift*n:
            out = reflect(out,[r])
            path.append(classes.get(tuple(out[:4]),"pure"))
        if k == 0:
            assert 0 in path or "pure" in path
            visits[g,c,0 in path,"pure" in path]+=1
        other = move_tag(tag,n)
        expected,expected_tag = packet(2-g,c,1-s,a,k)
        assert np.array_equal(expected,out) and np.array_equal(expected_tag,other)
        assert np.array_equal(stay,packet(g,c,1-s,a,k)[0])
        assert not np.array_equal(tag,other)
        assert np.array_equal(decode(stay,tag),decode(out,other))
        assert np.array_equal(decode(out,other),frame(0,k))
        # Undo the controlled return without storing the branch or reading g.
        for v,w in ((stay,tag),(out,other)):
            restored = move_tag(decode(v,w),2*int(classes[tuple(v[:4])]==2))
            assert np.array_equal(restored,w)
        assert np.array_equal(reflect(reflect(out,weak),shift*(3-n)),live)
        assert np.array_equal(move_tag(other,3-n),tag)
        counts[g,c]+=1
    print("intermediates g,colour,vector,pure",visits)
    print("omitted input, colour, cases, raw overlap, decoded overlap")
    for (g,c),n in sorted(counts.items()):
        print(g,c,n,0,1)
    # Fixed event on active bank versus static idle.
    def step(g,b):
        return (2-g if b else g,b)
    states = list(product(range(3),range(2)))
    traces = {(g,step(g,b)[0],step(*step(g,b))[0]) for g,b in states}
    assert len(traces)==5 and all(step(*step(*x))==x for x in states)
    print("minimal mixed-bank futures", sorted(traces))
    # For fixed active input the tag itself supplies the controls.
    assert len({tuple(move_tag(frame(1,k),1)) for k in range(8)})==8
    assert len({tuple(decode(*packet(g,c,s,a,k))) for g,c,s,a,k in
                product((0,2),range(3),range(2),range(8),range(8))})==8


def decoded_control():
    # Suppress the common weak sign exchange and the restored index.
    # The two routes then act as identity and exchange on the active pair.
    exchange = np.array([[0,1],[1,0]])
    for t in (1/3, 2/3):
        u = np.sqrt(1-t*t)*np.eye(2)+1j*t*exchange
        assert np.allclose(u.conj().T@u,np.eye(2))
        assert np.isclose(abs(u[1,0]),t)
        assert not np.isclose(t,pi/14)
    print("decoded norm-preserving controls admit different amplitudes")


if __name__ == "__main__":
    check()
    decoded_control()
