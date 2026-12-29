"""Modular evolution, optimal readout and binned Fisher information."""
from fractions import Fraction as Q
from math import comb, cosh, erfc, exp, gamma, pi, sqrt


def check_orbit():
    # Direct rational integration of 4 int_0^1 x^3/[1+s(1-x)]^7 dx
    for s in (Q(1, 100), Q(1, 2), Q(1), Q(3), Q(31, 5), Q(300)):
        val = sum((-1)**j * comb(3, j) * (1+s)**(3-j)
                  * (1-(1+s)**(j-6))/(6-j) for j in range(4))
        w = 1/(1+s)
        assert 4*val / s**4 == w*(10+4*w+w*w)/15


def detector():
    def phi(x):
        return exp(-x*x/2) / sqrt(2*pi)

    def tail(x):
        return erfc(x / sqrt(2)) / 2

    p = tail(1)
    f2 = 2/pi
    f3 = 2*phi(0.6)**2 / tail(0.6)
    f4 = 2*(phi(1)**2/p + (phi(0)-phi(1))**2/(0.5-p))
    assert f2*10/(2*pi) > 1 and f3*8/(2*pi) > 1
    assert f4*2048/(175*pi*pi) > 1
    def crossing(level):
        lo, hi = 0., 4.
        for _ in range(60):
            mid = (lo+hi)/2
            w = 1/cosh(mid/2)**2
            b = w*(10+4*w+w*w)/15
            if 1-3*b/7 < level:
                lo = mid
            else:
                hi = mid
        return (lo+hi)/2

    f5 = 8192/(1225*pi*pi)
    t4, tmax = crossing(f5*f4), crossing(f5)
    assert abs(t4-.42989918) < 1.e-7 and abs(tmax-.92980326) < 1.e-7
    print("Modular crossings: %.8f %.8f" % (t4,tmax))
    print("D    F_2     F_3     F_4     F_Y    (each divided by 2 D_R)")
    for D in (5, 6, 7, 8, 11):
        rho = (D+2)*(D+3)/(4*pi) * (gamma((D+3)/2)/gamma((D+4)/2))**2
        print(f"{D:2d}", *(f"{rho*f:7.3f}" for f in (f2, f3, f4, 1)))
