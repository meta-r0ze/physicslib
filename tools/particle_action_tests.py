"""Dimensionless controls, independent of measured values."""
from fractions import Fraction as F
from math import sin, sqrt, pi, isclose


def test_electron():
    for e in (1, 2, 10, 135, 136):
        energy = sqrt(1 + e*e)
        theta = energy/43
        assert (theta <= pi) == (e*e <= (pi*43)**2-1)
        assert isclose((e/energy)**2 + (1/energy)**2, 1)
        assert not isclose(sin(theta/2)**2, theta)
        assert isclose(sin(theta/2)**2, sin((2*pi-theta)/2)**2)


def test_passage():
    # Diagonal a+ib, complementary probability p. Each is realizable
    # by the SU(2) block [[z,sqrt(p)],[-sqrt(p),conj(z)]].
    for a, b in [(F(1), F(0)), (F(3,5), F(0)), (F(3,5), F(4,5))]:
        f = (1-a)/2
        assert 1-a*a-b*b == 4*f*(1-f)-b*b
    # Same flag, transfer ranging from zero to the upper bound.
    assert 4*F(1,5)*F(4,5) == F(16,25)
    # An inverse pair can restore a vector after two nonzero flags.
    def flag(x, y):
        return sum((a-b)**2 for a, b in zip(x, y))/4

    c, s = F(3,5), F(4,5)
    x = F(1), F(0)
    y = c*x[0]-s*x[1], s*x[0]+c*x[1]
    z = c*y[0]+s*y[1], -s*y[0]+c*y[1]
    assert flag(x, z) == 0 and flag(x, y)+flag(y, z) == F(2,5)
    for r in (F(1,3), F(3,5)):
        # Diagonal phase ambiguity persists at fixed comparison response.
        assert 4*((1-r)/2)*(1-(1-r)/2) == 1-r*r


def test_coefficients():
    # F1 distinct widths at fixed positive length and identical leg incidence.
    z = 43*pi+2
    assert 0 < (pi+2)/(z-4*pi) < (2*pi+2)/(z-4*pi) < 1
    assert 1/(2*z+pi) != 1/(2*z)
    # F3 equal strengths cancel. Required overlap ratio for a half-turn share.
    s = pi/21
    r = (1+s)/(1-s)
    assert isclose((r-1)/(r+1), s) and (2-2)/(2+2) == 0
    # F4/5 orientation and label ambiguity even at the same diagonal response.
    assert len({tuple((j+k)%3 for j in (0,2,1)) for k in range(3)}) == 3
    x = complex(3,4)/5
    assert x.real == x.conjugate().real and x.imag == -x.conjugate().imag
    # PMNS formula controls use the geometric index enclosure, not data.
    for index in (137.0359992, 137.0359993):
        a, b, d = pi/10, (1+pi/21)/2, 3/index
        cosine = ((1-a)-a*d)*(1-2*b)/(4*sqrt((1-a)*a*(1-b)*b*d))
        mags = sqrt(a), sqrt(b*(1-d)), sqrt(d)
        assert -1 < cosine < -0.5
        for i, m in enumerate(mags):
            ratio = m/(mags[(i+1)%3]*mags[(i+2)%3])
            assert ratio < 0.5 or ratio > 1
    # F6 universal rescaling disappears in ratios. C2 two nonzero fits.
    assert F(2,3)/F(4,3) == F(1,2)
    assert all(1+m*m < (43*pi)**2 for m in (F(1,2), F(1,3)))
    # Constant availability does not determine the occupied line clock.
    assert len({(43*pi-sqrt(1+e*e))/(43*pi) for e in (1,2)}) == 2


if __name__ == "__main__":
    test_electron()
    test_passage()
    test_coefficients()
