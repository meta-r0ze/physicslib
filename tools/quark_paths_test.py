"""Exact route sums in acting order. No comparison inputs."""
from itertools import permutations
from sympy import Matrix, eye, ones, symbols, sqrt, pi, I, Rational, expand, simplify

a,b,j,A,B,H = symbols("a b j A B H", positive=True)
x,y = symbols("x y", real=True)
u = x + I*y
z = 43*pi + 2 - Rational(1,167) - Rational(2,43) + Rational(334,32**3*5*172) + Rational(1,31*6*43**2)
# CKM.s23 interprets the promotion reading as a final port amplitude.
s = pi/14
d = 1/(2*z+pi)
h = sqrt(1-d*d)
p = (pi+2)/(z-4*pi)
r = p/h
k = sqrt((1-s*s)*(1-r*r))*d/(s*r)  # CKM.cornerRatio
values = dict(zip((a,b,j,A,B,H,x,y), (s,r,d,sqrt(1-s*s),sqrt(1-r*r),h,k,sqrt(1-k*k))))

def reduce_norm(expr):
    return expand(expand(expr).subs(y**2,1-x**2).expand().subs(
        {A**2:1-a*a,B**2:1-b*b,H**2:1-j*j}))

def passage(i,l,t,c,phase=1):
    m = eye(3)
    m[i,i] = m[l,l] = c
    m[i,l],m[l,i] = t*phase.conjugate(), -t*phase
    assert (m.H*m-eye(3)).applyfunc(reduce_norm) == eye(3)*0
    return m

routes = dict(C=passage(0,1,a,A), P=passage(1,2,b,B), J=passage(0,2,j,H,u))
for order in permutations("CPJ"):
    word = ''.join(order)
    v = eye(3)
    for step in order:
        v = routes[step]*v
    for gram in (v.H*v,v*v.H):
        assert (gram-eye(3)).applyfunc(reduce_norm) == eye(3)*0
    if word.index("C") > word.index("P"):
        continue
    t,f,g = {"JCP":(H*a*b,B,A),"CJP":(a*b,A*B,1),"CPJ":(H*a*b,A,B)}[word]
    assert expand(v[0,2]-g*j*u.conjugate()) == expand(v[2,0]-t+f*j*u) == 0
    excess = reduce_norm(v[2,0]*v[2,0].conjugate()-t*t+(f*j)**2)
    # Subtract before reducing squares, then check the actual booked phase.
    assert reduce_norm(excess - 2*f*j*(f*j-t*x)) == 0
    # The corner is exact for the written word only (QuarkPaths.adds_up_iff).
    residual = excess.subs(values)
    assert simplify(residual) == 0 if word == "CJP" else residual.evalf(20) > 0
    assert (simplify(v[0,2]-j*u.conjugate()) == 0) == (word == "CJP")
    print(word, "removal residual", 0 if word == "CJP" else residual.evalf(9))
    print(v.applyfunc(expand))
    print(v.subs(values).evalf(7))

# Equal spatial totals and equal input losses need not give a scalar Gram.
for m in (eye(3), ones(3)/sqrt(3)):
    loss = m/sqrt(172*3)
    for gram in (loss.H*loss,loss*loss.H):
        assert gram.diagonal() == eye(3).diagonal()/516
    assert (loss.H*loss == eye(3)/516) == (m == eye(3))
