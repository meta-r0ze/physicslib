"""Which unitary on the six ways carries the waves of the walk? (E8Action.Circulation, PortCoin)

The step at the momentum k is S(k) C with C = coin u e o. Its characteristic polynomial for e = o, and a Groebner basis for the case that
x^2 - 2 a (mean k) x + b divides it at each momentum with e != o.
"""
import sympy as sp, numpy as np, itertools
u,e,o,x=sp.symbols('u e o x'); c=sp.symbols('c0:3');
z=sp.symbols('z0:3')
ways=[(j,s) for j in range(3) for s in (1,-1)]
C=sp.Matrix(6,6,lambda a,b:(u-e)/6+((e+o)/2 if a==b else 0)+((e-o)/2 if a==b^1 else 0))
S=sp.zeros(6,6)
for b,(j,s) in enumerate(ways): S[b^1,b]=z[j]**s
P=sp.factor((x*sp.eye(6)-S*C).det(method='berkowitz'))
P=sp.expand(sp.simplify(P))
# P is linear in each c_j = cos k_j, so its values at c_j = 1, -1 fix it
Pc=0
for eps in itertools.product((1,-1),repeat=3):
    val=P.subs(dict(zip(z,eps))); w=1
    for j in range(3): w*=(1+eps[j]*c[j])/2
    Pc+=val*w
Pc=sp.expand(Pc)
t=np.random.default_rng(0).uniform(-3,3,3); sub={u:.3+.1j,e:.7,o:-.2j,x:.9}
print("multilinear ok",abs(complex(P.subs({z[j]:np.exp(1j*t[j]) for j in range(3)}).subs(sub))-complex(Pc.subs({c[j]:np.cos(t[j]) for j in range(3)}).subs(sub)))<1e-9)
print("e=o:",sp.factor(Pc.subs(o,e)))
s1=sum(c);
# remainder dividing by x^2-2 a m x + b, m=mean : require for all c
a,b=sp.symbols('a b')
R=sp.rem(sp.Poly(Pc,x),sp.Poly(x**2-2*a*(s1/3)*x+b,x))
eqs=[sp.factor(q) for q in sp.Poly(R.as_expr(),x,*c).coeffs()]
G=sp.groebner([q for q in eqs]+[sp.symbols('w')*u*e*o*(e-o)-1],sp.symbols('w'),a,b,u,e,o,order='grevlex')
print("if e != o, what is left (a = 0: no motion):",list(G.exprs)[:6])
