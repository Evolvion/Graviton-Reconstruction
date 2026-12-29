"""Angular integrals, analytic entropy and independent area series for a plane wave."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, prod


def check_null():
    # Integrate the sum over spin-two harmonics before simplifying
    # its radial integrals. Compare with the elementary expression.
    from math import sin, cos

    def F(y):
        if not y:
            return 0.
        j0 = sin(y)/y
        j1 = (j0-cos(y))/y
        return 1-j0*j0-3*j1*j1

    def response(x):
        return 630/x**4*(2*x*x/15-1+3/x**2*(1-(sin(x)/x)**2))

    def integral(x):
        def integrand(r):
            return r*r*(x*x*(1-r*r)-0.5)*F(x*r)
        n = 2048
        values = sum((4 if k%2 else 2)*integrand(k/n) for k in range(1,n))
        return 630/x**4*(F(x)/2+(values+integrand(1))/(3*n))

    for x in (0.5,1,2,4,8,12,24,45):
        assert abs(response(x)-integral(x)) < 1.e-9
    bound = Q(12*3*5*7,12**2)*(Q(1,3*5)+(1+Q(4,12))**2/16)
    assert bound == Q(14,9) and 0 < response(12) < bound < 6
    print("Null-wave curve passed. At x=12:",round(response(12),9))


@lru_cache(None)
def _bes(l,p):
    # Coefficient of y**p in the spherical Bessel function j_l(y).
    if p<l or (p-l)%2:
        return Q(0)
    k=(p-l)//2
    return Q((-1)**k,2**k*factorial(k)*prod(range(1,2*(l+k)+2,2)))


def _entropy_coefficient(i):
    if i<0:
        return Q(0)
    return 630*3*Q((-1)**((i+6)//2+1)*2**(i+7),factorial(i+8))


def _gap_coefficient(i):
    # The spherical Bessel sum for the area gap in Appendix E.
    t=Q(0)
    for l in range(2,(i+4)//2+1):
        for k in range(l,i+5-l):
            p=i+4-k
            t+=(2*l+1)*(_bes(l,k)*_bes(l,p)+_bes(l+1,k)*_bes(l+1,p))
    return Q(315,i+7)*t if t else Q(0)


@lru_cache(None)
def _area_coefficient(i):
    return _entropy_coefficient(i) + _gap_coefficient(i)


def area_series(x):
    """Normalized deficit for |x| <= 12, rounded only after rational evaluation."""
    x = Q(x)
    if abs(x) > 12:
        raise ValueError("Area series checked only on |x| <= 12")
    # Compare truncations at degrees 90 and 102 as in the Figure 1 check.
    x2 = x*x
    total = sum(_area_coefficient(i)*x2**(i//2) for i in range(0,92,2))
    tail = sum(_area_coefficient(i)*x2**(i//2) for i in range(92,104,2))
    assert abs(tail) < Q(1,10**18)
    return float(total+tail)


def check_null_area():
    def geo(i):
        # Coefficient of x^i from fixed-volume metric and harmonic time graph,
        # including the displaced spatial rim. D=4, a=R=1.
        # Divide 32 G hbar D by pi. Bulk and rim on the coordinate
        # sphere give 16/(15 x^2) and -64/(15 x^4). In angular degree l
        # the projection of h_rr has squared norm
        # 2 pi (2l+1) L (L-2) j_l(x)^2 / x^8. The spatial rim acts
        # by (x j_l' + 2 j_l), the time graph removes x^2 j_l^2
        # times (L-2)/(l(l-1)) in the same normalization.
        total = {-2:Q(16,15),-4:-Q(64,15)}.get(i,Q(0))
        for l in range(2,(i+8)//2+1):
            L=l*(l+1)
            for k in range(l,i+9-l,2):
                b=i+8-k
                t = (k+2)*(b+2)*_bes(l,k)*_bes(l,b)
                t-= Q(L-2,l*(l-1))*_bes(l,k)*_bes(l,b-2)
                total+=2*(2*l+1)*L*t
        return Q(2520,32)*total

    for i in range(-4,20,2):
        assert geo(i) == _area_coefficient(i)
    assert geo(0) == 7 and geo(2) == -Q(107,315)
    assert area_series(0) == 7
    # At the two low arguments of the trial compare the independent
    # geometric series through degree 18 with the full area calculation.
    tau, rho = Q(1,4), Q(1,5)
    for x in (tau/4, tau*(Q(1,4) + rho**6/100)):
        assert area_series(x) == float(sum(geo(i)*x**i for i in range(0,20,2)))
    points = [round(area_series(Q(i*3,2)),10) for i in range(9)]
    assert points == [7.0,6.288172866,4.669077473,3.0812617521,1.9959880554,
                      1.3545527582,0.9703718232,0.7260002123,0.5623529449]
    print("Direct area agrees through x^18. Figure 1 area samples:",points)
    check_radius_limit()
    return points


def blind_frequencies():
    """One zero of j3 in each interval, located by bisection."""
    from math import cos, sin
    def numerator(x):
        return (15-6*x*x)*sin(x)+(x**3-15*x)*cos(x)
    roots = []
    for left,right in ((6.,7.),(10.,11.)):
        assert numerator(left)*numerator(right)<0
        for _ in range(55):
            mid = (left+right)/2
            if numerator(left)*numerator(mid)<0:
                right = mid
            else:
                left = mid
        roots.append((left+right)/2)
    return roots


def check_radius_limit():
    """Certify the brackets without taking a floating-point root as exact."""
    from math import sin
    from checks.profiles import moment

    def multiplier(x):
        # Taylor through degree 41, with integrated absolute remainder.
        value = sum((-1)**i*x**(2*i)*moment(2*i)/factorial(2*i) for i in range(21))
        return value,x**42*moment(42)/factorial(42)

    for x,sign in ((6,1),(7,-1),(10,-1),(11,1)):
        value,error = multiplier(Q(x))
        assert sign*value > error
    # U(x) = 84 - 420/x² + 1890/x⁴ increases for x>3.
    upper = 84-Q(420,7**2)+Q(1890,7**4)
    lower = 84-Q(630,10**2)
    assert upper < Q(7622,100) < lower == Q(777,10)
    # Check the two Bessel identities of Appendix E coefficient by
    # coefficient. The unweighted sum is Si(2y)/(2y).
    for i in range(0,42,2):
        squares = [sum(_bes(l,k)*_bes(l,i-k) for k in range(l,i-l+1,2))
                   for l in range(i//2+1)]
        assert sum((2*l+1)*v for l,v in enumerate(squares)) == (i == 0)
        assert sum(squares) == Q((-1)**(i//2)*2**i,(i+1)*factorial(i+1))

    roots = [Q(str(x)) for x in blind_frequencies()]
    values = [area_series(z) for z in roots]
    for z in roots:
        value,error = multiplier(z)
        assert abs(value) <= error+Q(1,10**14)
    scaled = [float(z**2)*d for z,d in zip(roots,values)]
    assert [round(x,6) for x in scaled] == [75.012685,79.977780]
    def separation(tau):
        ratios = []
        for z,d in zip(roots,values):
            x = float(z)/tau
            B = 84-630/x**2+1890/x**4*(1-(sin(x)/x)**2)
            ratios.append(B/(float(z**2)*d))
        return ratios[0]-ratios[1]

    for tau in (.25,.1,.05,.01):
        assert .063 < separation(tau) < .070
    # The first pair alone does not provide a uniform separation.
    assert separation(.864) > 0 > separation(.865)

    # Low frequencies, equal pure-wave area. Check nonvanishing slope
    # of 7 F(k)/D(tau k) near k=1/4 using the series, including tau=0.
    k,h = Q(1,4),Q(1,10000)
    for tau in (Q(0),Q(1,16),Q(1,8),Q(1,4)):
        def target(x):
            f = sum(_entropy_coefficient(j)*x**j for j in range(0,40,2))
            return 7*float(f)/area_series(tau*x)
        slope = (target(k+h)-target(k-h))/(2*float(h))
        assert -.14 < slope < -.12
    print("Four-observer lower bound: exact multiplier signs and disjoint brackets,",
          "z²D(z) =",*[f"{x:.8f}" for x in scaled])
