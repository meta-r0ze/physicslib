"""Check (no data): F1(y) from the one-loop integrands alone (the JK form is used only as the target).

mu (mass 1) -> e (massless) + V (mass^2 Y), current gamma^a(1-g5), V polarization sum
P_ab = -g_ab + q_a q_b / Y (the neutrino pair's transverse tensor). Photon mass lam regulates
soft and collinear regions. Feynman gauge. UV: vertex + (1/2)(dZ_mu + dZ_e) is finite.
Output: R(Y) = (dGamma_virtual + dGamma_real)/Gamma_0 in units alpha/2pi, versus -F1/F0.
"""
import numpy as np, mpmath as mp, sys

g0 = np.array([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]], complex)
sx = np.array([[0,1],[1,0]], complex); sy = np.array([[0,-1j],[1j,0]]); sz = np.array([[1,0],[0,-1]], complex)
def gi(s):
    m = np.zeros((4,4), complex); m[:2,2:] = s; m[2:,:2] = -s; return m
G = np.array([g0, gi(sx), gi(sy), gi(sz)])          # gamma^mu
g5 = 1j*G[0]@G[1]@G[2]@G[3]
I4 = np.eye(4); met = np.array([1.,-1,-1,-1])
Gam = np.array([G[a]@(I4-g5) for a in range(4)])     # Gamma^a
def bar(M): return G[0]@np.conj(np.swapaxes(M,-1,-2))@G[0]
def sl(v):  # v[...,4] upper -> slash
    return np.einsum('...m,mij->...ij', v*met, G)
def Pab(q, Y):  # lower indices
    ql = q*met
    return -np.diag(met)[None] + ql[:,:,None]*ql[:,None,:]/Y if q.ndim == 2 else -np.diag(met) + np.outer(ql,ql)/Y

def tree_trace(Y, A):  # A: (4,4,4) matrices A^a ; returns sum P_ab Tr[p' A^a (p+1) Gbar^b]
    E0 = (1-Y)/2; pp = np.array([E0,0,0,E0]); p = np.array([1.,0,0,0]); q = p-pp
    P = Pab(q, Y); L = sl(pp); R = sl(p)+I4
    Gb = bar(Gam)
    return np.real(sum(P[a,b]*np.trace(L@A[a]@R@Gb[b]) for a in range(4) for b in range(4)))

def virtual(Y, lam):
    E0 = (1-Y)/2; pp = np.array([E0,0,0,E0]); p = np.array([1.,0,0,0]); ppd = (1-Y)/2
    S0 = tree_trace(Y, Gam)
    basis = [pp, p]
    D = np.zeros((2,2)); Ev = np.zeros(2)
    for i in range(2):
        for j in range(2):
            A = np.array([-2*sl(basis[i])@G[a]@sl(basis[j])@(I4-g5) for a in range(4)])
            D[i,j] = tree_trace(Y, A)
    for j in range(2):
        A = np.array([4*basis[j][a]*(I4+g5) for a in range(4)])
        Ev[j] = tree_trace(Y, A)
    l2 = lam**2
    # nodes: composite GL in log variables
    xg, wg = np.polynomial.legendre.leggauss(16)
    def panels(a, b, n):
        e = np.linspace(a, b, n+1); X = []; W = []
        for lo, hi in zip(e[:-1], e[1:]):
            X.append((hi-lo)/2*xg+(hi+lo)/2); W.append((hi-lo)/2*wg)
        return np.concatenate(X), np.concatenate(W)
    Rmax = 2*abs(np.log(lam))+40
    r, wr = panels(0, Rmax, 120)
    # u in [0,1/2] as u = e^{-r}/2 ; u in [1/2,1] as 1-u = e^{-r}/2
    us = np.concatenate([np.exp(-r)/2, 1-np.exp(-r)/2]); wu = np.concatenate([wr*np.exp(-r)/2]*2)
    omu = np.concatenate([1-np.exp(-r)/2, np.exp(-r)/2])
    s, ws = panels(0, Rmax, 120); t = np.exp(-s); wt = ws*t; omt = -np.expm1(-s)
    U = us[:,None]; OU = omu[:,None]; V = OU*t[None,:]; W = wu[:,None]*wt[None,:]*OU
    X = OU*omt[None,:]
    Dl = V**2 + 2*U*V*ppd + X*l2
    a = [OU, -V]; b = [-U, 1-V]
    Nval = sum(b[i]*a[j]*D[i,j] for i in range(2) for j in range(2)) + a[0]*Ev[0] + a[1]*Ev[1]
    vert = np.sum(W*2*((-np.log(Dl))*S0 - Nval/(2*Dl))) + (-2)*S0
    mp.mp.dps = 20
    Smu = mp.quad(lambda x: 2*(1-x)*mp.log(x**2+(1-x)*l2) + 2*(1-x)
                  + 2*(2*(1-x)-4)*(x**2-x)/(x**2+(1-x)*l2), sorted(set([0.0, 1.0] + [p for p in (lam, 10*lam, 0.01) if 0 < p < 1])))
    Se = np.log(l2) + 0.5
    return (vert + 0.5*(float(Smu)+Se)*S0)/S0

def real(Y, lam, nw=60, nc=80):
    E0 = (1-Y)/2; l2 = lam**2
    S0 = tree_trace(Y, Gam)
    wmax = (1+l2-Y)/2
    xg, wg = np.polynomial.legendre.leggauss(16)
    def panels(a, b, n):
        e = np.linspace(a, b, n+1); X = []; W = []
        for lo, hi in zip(e[:-1], e[1:]):
            X.append((hi-lo)/2*xg+(hi+lo)/2); W.append((hi-lo)/2*wg)
        return np.concatenate(X), np.concatenate(W)
    tau, wtau = panels(0, np.log(wmax/lam), nw)
    om = lam*np.exp(tau); wom = wtau*om
    S = 2*abs(np.log(lam))+40
    s, ws = panels(0, S, nc); omc = 2*np.exp(-s); wc = ws*omc   # omc = 1-c
    OM, OC = np.meshgrid(om, omc, indexing='ij'); WW = np.outer(wom, wc)
    OM = OM.ravel(); OC = OC.ravel(); WW = WW.ravel()
    k = np.sqrt(OM**2-l2); c = 1-OC; sn = np.sqrt(OC*(2-OC))
    dmk = l2/(OM+k)                            # omega - |k|
    den = 1-OM+k*c
    E = (1+l2-Y-2*OM)/(2*den)
    jac = E*k/den                              # |dE/dc|
    pk_e = E*(dmk + k*OC)                      # p'.k
    sek = 2*pk_e + l2
    dmu = l2 - 2*OM
    N = len(OM); tot = 0.0
    G0b = bar(Gam)
    for st in range(0, N, 4000):
        sl_ = slice(st, min(N, st+4000)); n = sl_.stop-sl_.start
        Ee = E[sl_]
        pp = np.stack([Ee, Ee*sn[sl_], 0*Ee, Ee*c[sl_]], 1)
        kk = np.stack([OM[sl_], 0*Ee, 0*Ee, k[sl_]], 1)
        p = np.tile([1.,0,0,0], (n,1)); q = p-pp-kk
        P = Pab(q, Y)
        Lp = sl(pp); Rm = sl(p)+I4
        A1 = sl(pp+kk)/sek[sl_][:,None,None]          # (n,4,4)
        B1 = (sl(p-kk)+I4)/dmu[sl_][:,None,None]
        acc = np.zeros(n)
        for rho in range(4):
            Rr = (np.einsum('ij,njk,akl->nail', G[rho], A1, Gam)
                  + np.einsum('aij,njk,kl->nail', Gam, B1, G[rho]))   # (n,a,4,4)
            Xa = np.einsum('nij,najk,nkl->nail', Lp, Rr, Rm)
            Yb = bar(Rr)
            T = np.einsum('naij,nbji->nab', Xa, Yb)
            acc += -met[rho]*np.real(np.einsum('nab,nab->n', P, T))
        tot += np.sum(acc*WW[sl_]*jac[sl_])
    return tot/(E0*S0)

def F1(y):
    F0 = 2*(1-y)**2*(1+2*y)
    return (F0*(mp.pi**2 + 2*mp.polylog(2, y) - 2*mp.polylog(2, 1-y))
            + 4*y*(1-y-2*y**2)*mp.log(y) + 2*(1-y)**2*(5+4*y)*mp.log(1-y) - (1-y)*(5+9*y-6*y**2)), F0

if __name__ == '__main__':
    # Run 2026-12-06 (about 2 min per real integral):
    #   Y=0.05 lam=1e-5: sum -3.960979, target -3.961495
    #   Y=0.3  lam=1e-5: sum -3.684898, target -3.685432  (lam=1e-2,1e-3,1e-4: -3.5627, -3.6728, -3.6839)
    #   Y=0.7  lam=1e-5: sum -2.848918, target -2.849645
    # The gap falls with lam toward 0; the rest at 1e-5 is lam and quadrature, about 5e-4.
    Y = float(sys.argv[1]) if len(sys.argv) > 1 else 0.3
    f1, f0 = F1(Y)
    print('Y =', Y, ' target -F1/F0 =', float(-f1/f0))
    for lam in [1e-3, 1e-4]:
        v = virtual(Y, lam); r = real(Y, lam)
        print(f'lam={lam:g}  virt={v:.6f}  real={r:.6f}  sum={v+r:.6f}')
