"""Exact counterfamily on DetunedWire with exchange, fixed product and resonance."""
from sympy import Matrix, diag, eye, symbols, factor, sqrt, limit, oo, simplify

t, x = symbols('t x', positive=True)
K, k = t**2, 1/t
assert K*k*k == 1
M = diag(K,k,k)*Matrix([[-1,0,k],[K,-1,0],[0,k,-1]])
G = M*M.T
s = t**2+t**-2
T, P = s**2+2*s-2, (s+1)**2
D = (s**2-4)*s*(s+4)
assert factor((x*eye(3)-G).det()-x*(x*x-T*x+P)) == 0
assert factor(T*T-4*P-D) == 0
assert G.subs(t,1).eigenvals() == {0:1,3:2}
assert M.rank() == 2
ratio = 4*P/(T+sqrt(D))**2
assert ratio.subs(t,1) == 1 and limit(ratio,t,oo) == 0
assert simplify(ratio.subs(t,1/t)-ratio) == 0
# A single local insertion lifts the zero without modifying the cycle.
e = symbols('e')
assert factor((M+diag(K*e,0,0)).det()-e) == 0
# Diagonal paired flips at a fixed crossing can realize any three weights.
w = symbols('w:3', nonnegative=True)
y = symbols('y:3', nonzero=True, real=True)
Y = Matrix([[0,0,y[2]],[y[0],0,0],[0,y[1],0]])
N = diag(*(a*b for a,b in zip(w,y)))*Y.inv()
assert N*N.T == diag(*(a*a for a in w))
print("Exact resonance, full ratio range, insertion lift and paired Gram passed.")
