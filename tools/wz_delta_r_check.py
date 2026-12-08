#!/usr/bin/env python3
"""W/Z absolute masses: what the E8 values compute and what is missing (PMConstants TODO). stdlib only.

E8 values: alpha(0) (substrate), v from G_F (ElectroweakE8.vev, 246.2196 GeV), sin^2 = clockRatio
= 1849/8295 (the pole-mass ratio, 1 - mW^2/mZ^2). ElectroweakE8 sets g^2 = 4 pi alpha(0)/sin^2, so
mW = sqrt(pi alpha(0) / (sqrt2 G_F sin^2)): the tree-level on-shell relation. The measured pole
masses obey mW^2 sin^2 = pi alpha(0) / (sqrt2 G_F (1 - Delta r)). This prints the needed Delta r
(same for W and Z) and its pieces: leptonic Delta alpha from FC's lepton rows (E8), then the
hadronic Delta alpha (data, not yet E8) and the top rho term (E8 t row).
"""
import math
a0=1/137.035999; GF=1.1663787e-5; s2=1849/8295; c2=1-s2
mW0=math.sqrt(math.pi*a0/(math.sqrt(2)*GF*s2)); mZ0=mW0/math.sqrt(c2)
print(f"tree (alpha(0)): mW {mW0:.4f}  mZ {mZ0:.4f}")
mWd,mZd=80.3692,91.1876
print(f"needed Delta r: W {1-(mW0/mWd)**2:.5f}  Z {1-(mZ0/mZd)**2:.5f}")
me=0.51099895e-3; rows=[1,206.7682722,3477.3675]   # FC lepton rows, electron units
dal=sum(a0/(3*math.pi)*(math.log(mZ0**2/(r*me)**2)-5/3) for r in rows)
dahad=0.02766                                       # data (not E8)
drho=507/(5504*math.pi**2)                          # E8 t row: 3 y^2/(32 pi^2), y^2 = 169/172 (FC TopScreening)
for name,dr in [("leptons (E8 rows)",dal),("+ hadrons (data)",dal+dahad),
                ("+ top rho (E8 t row)",dal+dahad-c2/s2*drho)]:
    mW=mW0/math.sqrt(1-dr); print(f"{name:20s} Delta r {dr:.4f}  mW {mW:.3f}  mZ {mW/math.sqrt(c2):.3f}")
print("SM remainder (vertex, box, Higgs, subleading top) is about +0.009 on Delta r.")
