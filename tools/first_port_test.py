"""Receipt, return and maintenance controls. No amplitude inputs."""
from collections import Counter
from itertools import product
import numpy as np
from first_transfer_test import packet, carrier, move_tag, weak, shift, reflect, classes


def fire(state, change):
    live,tag = state
    n = {2:1,1:2}[classes[tuple(live[:4])]] if change else 0
    return reflect(live,weak+shift*n),move_tag(tag,n),len(weak+shift*n)


def pair_test():
    results = Counter()
    for g,c,s,a,k in product((0,2),range(3),range(2),range(8),range(8)):
        x = packet(g,c,s,a,k)
        paths = []
        for change in (False,True):
            l,t,n = fire(x,change)
            L,T,m = fire((l,t),not change)
            addr = 2-g if change else g
            assert np.array_equal(t,packet(addr,c,1-s,a,k)[1])
            # HeavyFlipControl.write_clean on the intermediate wire
            guard = addr == 0
            bit = guard and (1-s == 1)
            paths.append((L,T,n+m,t,guard,bit,n))
        left,right = paths
        assert all(np.array_equal(left[i],right[i]) for i in range(3))
        assert not np.array_equal(left[3],right[3])
        assert left[4]!=right[4] and left[6]!=right[6]
        assert (left[5]==right[5]) == (s==1)
        results[c,1-s,left[5]==right[5]]+=1
    print("colour, intermediate sign, equal writer records",results)


def reference_test():
    # Conditional shared-register test. Protect the signed reference axis
    # on the first factor for every amplitude. Block both ends of an edge.
    protected = {tuple(np.r_[carrier(0,i),carrier(0,a)]) for i,a in product(range(2),range(8))}
    def guarded(x,r):
        y = reflect(x,[r])
        return x if tuple(x) in protected or tuple(y) in protected else y
    for x in protected:
        for r in weak+shift:
            assert np.array_equal(guarded(np.array(x),r),x)
        assert tuple(reflect(np.array(x),shift)) not in protected
    for g,c,s,a in product((0,2),range(3),range(2),range(8)):
        x = packet(g,c,s,a,0)[0]
        for r in weak+shift*(1 if g==0 else 2):
            y = guarded(x,r)
            assert np.array_equal(guarded(y,r),x)
            assert np.array_equal(y,reflect(x,[r]))
            x = y
    collisions = []
    for k in range(8):
        x = packet(0,0,0,0,k)[1]
        x = np.r_[x,x]
        for r in shift:
            x = reflect(x,[r])
            if tuple(x) in protected:
                collisions.append(k)
                break
    print("protected live prefixes pass, diagonal companion collisions", collisions)
    assert set(collisions)=={0,1}


def calendar():
    slots = sorted(set(range(43))-{43*k//11 for k in range(11)})
    assert len(slots)==32
    # Short serial template. Check two export placements around charged current.
    for export in (64,69):
        jobs = [(1,24),(25,12),(37,1),(38,1),(40,24),(67,1),(68,1),(export,1)]
        assert all(i%43 in slots for i,d in jobs)
        assert all(i+d<=j for (i,d),(j,_) in zip(sorted(jobs),sorted(jobs)[1:]))
        assert 40+24<=export and 67+1<=68
    # One full exchange per visit on an open line, clean right stream.
    for visit in range(1,44):
        live,record = {-visit},set()
        for t in range(1,44):
            live = {i+1 for i in live}
            record = {i-1 for i in record}
            if 0 in live:
                live.remove(0)
                record.add(0)
            assert record == ({visit-t} if t>=visit else set())
    print("export before or after, all 43 open-line visits traced")


if __name__ == "__main__":
    pair_test()
    reference_test()
    calendar()
