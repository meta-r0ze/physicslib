"""Charged-current normalization audit. Run from physicslib with Python 3.

Independent unit and factor checks against the Lean enclosures. Frozen
comparisons come from e8p Experimental, never from a fit to either rate.
The muon loop and W factors use midpoints of MuonDecay's certified bounds.
"""
from math import isclose, log, pi, sqrt

# E8Substrate.geometricIndex_exact and ElectroweakE8.vevRatio.
margin = 1 / (31 * 6 * 43**2)
Z = 43*pi + 2 - 1/167 - 2/43 + 334/(32**3 * 5 * 172) + margin
alpha = 1/Z
v = (2*43**2 - 16 - 4*43)*Z*(1 + alpha/(4 + 2/(4*pi)))*(1 - margin/3)
gf = 1/(sqrt(2)*v**2)
me = 0.51099895069
hbar = 197.3269804593024659/2.99792458e23
electron_time = hbar/me

# RowTemplate.row_mu and CompositeTemplate's two charged rows.
mu = 5*43 - 2 - 2*pi + 7*alpha/(1-alpha) + 43*margin/216
mp = 2*Z - 10 + 1/14 + 5 + 4 - 1.5*alpha
mk = 7*Z - 5 + 4*pi - 1/sqrt(2) - 1.5*alpha
s12 = pi/14
c13 = sqrt(1 - (2*Z + pi)**-2)
ud, us = sqrt(1-s12**2)*c13, s12*c13
q2 = 515/516
fp, fk = v/1890, v/1593
# Supplied full inclusive corrections (Rosner et al., Eq. 4).
dp, dk = 0.0176, 0.0107


def phase(m, parent):
    return (1 - (m/parent)**2)**2


def partial(parent, f, mixing, delta):
    width = gf**2*f**2*parent*mu**2*phase(mu, parent)/(8*pi)
    seconds = electron_time/width/(q2*mixing**2*(1+delta))
    # Independent GeV calculation using the dressed amplitude.
    u = me/1000
    gev_width = ((gf/u**2 * sqrt(q2)*mixing * (f*u) * (mu*u))**2
                 * (parent*u) * phase(mu, parent) * (1+delta)/(8*pi))
    assert isclose(seconds, hbar/1000/gev_width, rel_tol=1e-13)
    return seconds


tp, tk = partial(mp, fp, ud, dp), partial(mk, fk, us, dk)
ratio = (us/ud * fk/fp)**2 * mk/mp * phase(mu, mk)/phase(mu, mp) * (1+dk)/(1+dp)
assert isclose(tp/tk, ratio, rel_tol=1e-13)
assert 2.61592e-8 < tp < 2.61602e-8 and 1.99692e-8 < tk < 1.99700e-8
assert 1.309978 < ratio < 1.309980


def electron_phase(m):
    r = 1/m**2
    return 1 - 8*r + 8*r**3 - r**4 - 12*r**2*log(r)


rad, w = 0.99580181, 1.0000010745
tm = electron_time*192*pi**3/(gf**2*mu**5*electron_phase(mu)*rad*w)
assert 2.1969728e-6 < tm < 2.1969821e-6
print("G_F (electron, GeV), electron time, hbar", gf, gf/(me/1000)**2, electron_time, hbar)
print("m_mu, m_pi, m_K (electron)", mu, mp, mk)
print("m_mu, m_pi, f_pi, f_K (MeV)", mu*me, mp*me, fp*me, fk*me)
print("bare ud, dressed ud, bare us", ud, sqrt(q2)*ud, us)
assert 130.27 < fp*me < 130.28 and 154.56 < fk*me < 154.57
assert 206.7682722 < mu < 206.7682723
assert 139.570411 < mp*me < 139.570412 and 493.676245 < mk*me < 493.676246
print("phases pi, mu", phase(mu,mp), electron_phase(mu))
print("tree times pi, mu", tp*q2*ud**2*(1+dp), tm*rad*w)
for key, factor in [('ud squared', ud**2), ('q²', q2), ('dressed ud squared', q2*ud**2),
                    ('pi phase',phase(mu,mp)), ('pi radiation',1+dp),
                    ('mu phase',electron_phase(mu)), ('mu radiation',rad), ('W',w)]:
    print(key, factor, "lifetime % vs unity", 100*(1/factor-1))

# One-factor substitutions. Mass powers exclude the separate phase effect.
refp, refk = 26.033e-9/0.9998770, 12.380e-9/0.6356
mr, pr = 206.7682827, 139.57039/me
g = (1.1663788e-5/(gf/(me/1000)**2))**2
baseline = 1
for key, change in [('GF',g), ('fpi',(130.2/(fp*me))**2), ('dressed ud',(.97367/ud)**2/q2),
                    ('mu squared',(mr/mu)**2), ('parent',pr/mp),
                    ('phase',phase(mr,pr)/phase(mu,mp))]:
    print(key,"lifetime % vs e8p input",100*(change-1))
    baseline *= change
print("mu fifth and phase % vs e8p", 100*((mr/mu)**5-1),100*(electron_phase(mr)/electron_phase(mu)-1))
print("reference-input residual %",100*(tp/baseline/refp-1))
for key, val, ref in [('pi',tp,refp),('K',tk,refk),('ratio',ratio,refp/refk),('mu',tm,2.1969811e-6)]:
    print(key,val,ref,100*(val/ref-1))
print("pi dressed product MeV, implied at fixed delta",sqrt(q2)*ud*fp*me,sqrt(q2)*ud*fp*me*sqrt(tp/refp))
print("implied f_pi, f_K separately",fp*me*sqrt(tp/refp),fk*me*sqrt(tk/refk))
print("delta-only sensitivity %, residual in supplied delta errors",100*.0021/(1+dp),(tp/refp-1)*(1+dp)/.0021)
print("pi gap % without dressing, twice dressed",100*(tp*q2/refp-1),100*(tp/q2/refp-1))
