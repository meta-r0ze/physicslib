"""Persistence controls only. No experimental inputs or fitted prices."""
from fractions import Fraction as F
from itertools import product
from math import pi, sin, sqrt, isclose
import numpy as np


def schedules():
    # Same flagged visits as FirstPort.export_order. Heavy writer requires
    # position/sector, chargedCurrent requires doublet. Export has no visitFlag.
    common = {"position","sector","doublet"}
    for extra in (set(),{"recordExport"}):
        assert ((common|extra) & common)==common
    # Compare incremental recurring accounts. No termination cost assumption.
    for export, inverse in ((1,0),(1,1),(1,2)):
        costs = {"early":export,"late":export,"absent":inverse}
        print("export/return", export, inverse, "minima",
              [k for k,v in costs.items() if v==min(costs.values())])
    # A positive registration floor does not bound the other work.
    subtotal = (1,1,1,3,2)
    floors = (1,1,0,1,0)
    for winner in range(len(floors)):
        base = [s+f for s,f in zip(subtotal,floors)]
        cost = [x+(0 if i==winner else base[winner]+1) for i,x in enumerate(base)]
        assert cost.index(min(cost)) == winner and cost.count(min(cost)) == 1
    # Export time alone is insufficient: a guard survives, a clean bit does not.
    for sign in (0,1):
        bits = [sign,0]
        assert (bits[0] == bits[1]) == (sign==0)
        assert [bits[0]^sign,bits[1]] == [0,0]


def inverse_return():
    # Local split --> attach residuals --> inverse split. Recompute failure
    # from the unwanted output port, independently of the closed formula.
    e = np.array([1.,0.],complex)
    for p,z in product((0,1/7,1/2,1), (1,0,-1,1j,0.5)):
        u = np.array([[sqrt(1-p),-sqrt(p)],[sqrt(p),sqrt(1-p)]])
        other = np.array([z,sqrt(1-abs(z)**2)])
        paths = u[:,0,None]*np.stack([e,other])
        out = u.T@paths
        flag = np.linalg.norm(e-other)**2/4
        assert np.isclose(np.linalg.norm(out[1])**2,4*p*(1-p)*flag)
        assert np.isclose(np.linalg.norm(paths)**2,1)
    print("orthogonal export at p=1/2: return failure", 1/2)
    # Distinct orthogonal histories need not be stored if the input is one
    # coherent alternative. This count assumes independent classical demands.
    assert 2**4 > 8


def aperture():
    # Rational amplitude units of total demand. Enumerate 6+8 orbit laws.
    laws = []
    for i in range(57):
        a = F(i,336)
        b = (1-6*a)/8
        cost = 6*a*a+8*b*b
        assert cost-F(1,14) == 6*(a-F(1,14))**2+8*(b-F(1,14))**2
        laws.append((cost,min(a,b),a,b))
    assert min(laws)[2:] == (F(1,14),)*2
    assert max(laws,key=lambda x:x[1])[2:] == (F(1,14),)*2
    unequal = min(laws,key=lambda x:6*x[2]**2+16*x[3]**2)
    assert unequal[2]!=unequal[3]
    print("weighted winner on grid", unequal[2:])
    # Equal conditional channel frequencies for arbitrary total activity.
    for t in (F(1,10),F(1,5)):
        assert t*t/(14*t*t)==F(1,14)
    # One input column with disjoint outputs versus separate visits.
    share = pi/14
    print("linear, rotation, probability",share,sin(share),sqrt(share))
    assert 14*share**2 < 1 < 14*share
    # Selected shares cannot saturate an entire 14-outcome Born column.
    assert not isclose(14*share**2,1)
    # Uniform clean solution vs every two-orbit test including leakage.
    for _,_,a,b in laws:
        for flag in (0,.5,1):
            def cost(t):
                p = (pi*float(t))**2
                return p+4*p*(1-p)*flag
            gap = 6*cost(a)+8*cost(b)-14*share**2
            assert gap > -1e-12
            assert (abs(gap)<1e-12) == (a==b and flag==0)


if __name__ == "__main__":
    schedules()
    inverse_return()
    aperture()
