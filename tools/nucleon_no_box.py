#!/usr/bin/env python3
"""g_A with no box for a quark, by number (src/HadronConstants/TODO.md). A test and not a scored value.

The table is from tools/nucleon_scaling.py with N = 12: price of a link, rate times size, size, spin kept. The price of a link is fixed by the
row itself: the dressed size is 4 / m_p, and the bare rate times the bare size is what the cloud of tools/nucleon_cloud_exact.py leaves of it.
The shape of a quark in the vertex of the pion is still that of the carrier cube, with its size fitted to the same core. The zero of the
total is that no hop and no link cost nothing, and this is a reading (HadronAction.CommonRate.any_rate).

    python3 tools/nucleon_no_box.py
"""
import sys,io,contextlib,pathlib,numpy as np,math
from scipy.optimize import brentq
tool=str(pathlib.Path(__file__).resolve().parent/'nucleon_cloud_exact.py'); sys.argv=[tool,'3','3','4.5']
with contextlib.redirect_stdout(io.StringIO()): exec(open(tool).read().split("if __name__")[0].replace('__file__',repr(tool)))
# N=12: s, rate*size, size, spin
T=np.array([[2,3.266,.546,.8365],[1.7,3.945,.686,.7948],[1.5,4.392,.795,.7618],[1,5.189,1.101,.6773]])[::-1]
mp=938.272/197.327
def get(mr): return [np.interp(mr,T[::-1][:,1],T[::-1][:,k]) for k in (0,2,3)]
S=.826
for it in range(4):
    sc=(S/.826)**2; a=brentq(lambda x:solve(x,sc)[2]-.84124,.5,.9,xtol=2e-4); r=solve(a,sc); core=(2/3)**.5*1.3536*a
    bare=(938.27-r[4])/197.327*core; s,size,S=get(bare)
    keep=r[0]/(5/3*rho.sum()); print('a',round(a,4),'core',round(core,4),'cloud keeps',round(keep,4),'bare M r',round(bare,3),'s',round(float(s),3),'spin',round(float(S),4),'gA',round(5/3*S*keep,4),'place fm',round(core/size,3))
