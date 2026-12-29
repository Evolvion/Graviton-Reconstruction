"""Finite probes for an axisymmetric reference plus an unknown plane wave.

The estimator takes four readings per event. The test data are generated
separately by decomposing a polynomial wave into scalar harmonics.
All exact comparisons use fractions. The recovery uses complex floats.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, cos, factorial, fsum, pi, sin, sqrt

from checks.reconstruction import probe

GAMMA = Q(5, 4)
GAIN = Q(4725, 32)


def recover_profile(readings, eta, rho):
    """Rows are d_phi in increasing angular order 0, pi/4, pi/2, 3pi/4.

    Set rho=0 for leading readings. The result estimates f at the input
    events. For finite probes the exact output without noise is its average.
    """
    if eta <= 0 or rho < 0:
        raise ValueError("A positive reference amplitude and nonnegative radius are required")
    scale = float(GAIN) * eta * (rho**6 if rho else 1)
    return [complex(c-a, d-b)/scale for a, b, c, d in readings]


def cells_pairing(knots, left, right, p, q, diagonal=False):
    """Integrate Re(conj(left(s)) right(t)) (1+s)^p (1-t)^q.

    Integrate over s<t or on the diagonal with measure ds. Each cell has
    power coefficients in the local coordinate (s-knots[i])/step.
    """
    def weight(coeff, x, dx, degree):
        a = list(coeff)
        for _ in range(degree):
            a = [c*x+d*dx for c,d in zip(a+[0], [0]+a)]
        return a

    primitive = 0j
    terms = []
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        x = knots[i]
        step = knots[i+1]-x
        inner = weight(a,1+x,step,p)
        outer = weight(b,1-x,-step,q)
        if not diagonal:
            inner = [primitive]+[step*c/(j+1) for j,c in enumerate(inner)]
            primitive = sum(inner)
        terms.append(step*fsum((a0.conjugate()*b0).real/(l+j+1)
                     for l,a0 in enumerate(inner) for j,b0 in enumerate(outer)))
    return fsum(terms)


def profile_pairing(values, p, q, diagonal=False):
    """Pair a piecewise linear interpolant with itself on a uniform grid."""
    if len(values) < 2:
        raise ValueError("Need both endpoints")
    knots = [2*i/(len(values)-1)-1 for i in range(len(values))]
    cells = [(x,y-x) for x,y in zip(values,values[1:])]
    return cells_pairing(knots,cells,cells,p,q,diagonal)


def natural_spline(values, delta):
    """Thin a uniform grid at the sample error scale. Use no exterior data."""
    n = len(values)-1
    if n < 1 or delta < 0:
        raise ValueError("Need both endpoints and a nonnegative error bound")
    m = n
    while m > 1 and 2/m < sqrt(delta):
        m //= 2
    indices = [i*n//m for i in range(m+1)]
    knots = [2*i/n-1 for i in indices]
    u = [values[i] for i in indices]
    h = [b-a for a,b in zip(knots,knots[1:])]
    # Eliminate the subdiagonal, scaling each row to unit diagonal.
    up, d = [0.]*(m+1), [0j]*(m+1)
    for i in range(1,m):
        l, r = h[i-1:i+1]
        rhs = 6*((u[i+1]-u[i])/r-(u[i]-u[i-1])/l)
        den = 2*(l+r)-l*up[i-1]
        up[i], d[i] = r/den, (rhs-l*d[i-1])/den
    for i in range(m-1,0,-1):
        d[i] -= up[i]*d[i+1]
    spline = [(u[i],u[i+1]-u[i]-b*b*(2*d[i]+d[i+1])/6,
               b*b*d[i]/2,b*b*(d[i+1]-d[i])/6) for i,b in enumerate(h)]
    second = [(a,b-a) for a,b in zip(d,d[1:])]
    return knots,spline,second


def spline_forms(knots, q, d):
    """Quadratic forms for a C^2 piecewise polynomial q with d=q''."""
    def pair(a,b,p=3,r=3,diag=False):
        return cells_pairing(knots,a,b,p,r,diag)
    energy = 105/4*pair(q,q)
    linear = 105/8*(pair(d,q)+pair(q,d))
    mixed = 315/4*(pair(d,q,1,3)+pair(q,d,3,1)-pair(d,q,2,2,True))
    square = 105/4*pair(d,d)
    return energy,linear,mixed,square


def twice_corrected_entropy(values, eta, rho, sigma):
    """Return one-radius estimates with one and two corrections on the same spline."""
    if rho <= 0 or eta <= 0:
        raise ValueError("Need a positive radius and reference")
    delta = 2*sqrt(2)*sigma/(float(GAIN)*eta*rho**6)
    energy,linear,mixed,square = spline_forms(*natural_spline(values,delta))
    tau2 = (float(GAMMA)*rho)**2
    a,b = 1/18,1/792
    first = 36*eta**2+energy-2*a*tau2*linear
    return first, first-tau2**2*((2*b-2*a*a)*mixed-a*a*square)


def profile_entropy(values, eta):
    """Integrate 105 J^3 on the uniform linear interpolant."""
    return 36*eta**2 + 105/4*profile_pairing(values,3,3)


def curvature_pairing(values):
    """Real pairing with (Tg)'' including the distributional diagonal."""
    return 315/4*(profile_pairing(values,1,3)+profile_pairing(values,3,1)
                  -profile_pairing(values,2,2,diagonal=True))


def corrected_entropy(values, eta, rho):
    """One-radius estimator. Both derivatives act on the known kernel."""
    return profile_entropy(values,eta) - (float(GAMMA)*rho)**2/9*curvature_pairing(values)


# Rational reference calculation. mu is the cosine of the polar angle.
def integral(n):
    """Integral of mu^n on [-1,1]."""
    return Q(2,n+1) if n % 2 == 0 else Q(0)


@lru_cache(None)
def projection(m, ell):
    """Project (-mu)^m (1-mu^2) on the unnormalized associated P_ell^2."""
    if m < 0 or m+2 < ell or (m+ell) % 2:
        return Q(0)
    total = Q(0)
    for k in range((ell-2)//2+1):
        p = ell-2*k
        leg = Q((-1)**k*factorial(2*ell-2*k),
                2**ell*factorial(k)*factorial(ell-k)*factorial(p))
        i = m+p-2
        total += leg*p*(p-1)*(integral(i)-2*integral(i+2)+integral(i+4))
    return (-1)**m * total


@lru_cache(None)
def modes(m, n):
    """Entropy and area pairings of s^m Y and s^n Y on the unit ball.

    The two real polarizations have equal norm. The static square in the
    gap uses the magnetic half and the velocity primitive the electric half.
    """
    entropy = gap = Q(0)
    for ell in range(2,min(m,n)+3):
        L = ell*(ell+1)
        weight = Q(2520*(2*ell+1),16*(L*(L-2))**2*(m+n+7))
        z = projection(m,ell)*projection(n,ell)
        v = m*n*projection(m-1,ell)*projection(n-1,ell)
        entropy += weight*(((m+2)*(n+2)+L)*z+v)/(m+n+5) + weight*z
        gap += weight*(z+v/((m+ell+4)*(n+ell+4)))/2
    return entropy, entropy+gap


def kernel(m, n):
    """Direct integral of the claimed cubic Green kernel on monomials."""
    def triangle(i,j):
        return sum(Q(comb(3,k)*comb(3,l)*(-1)**l, i+k+1) *
                   (integral(j+l+i+k+1)-(-1)**(i+k+1)*integral(j+l))
                   for k in range(4) for l in range(4))
    return Q(105,8)*(triangle(m,n)+triangle(n,m))


def moment(m):
    return Q(35,32)*sum((-1)**j*comb(3,j)*integral(m+2*j) for j in range(4))


@lru_cache(maxsize=256)
def area(q, y, angle):
    """Leading reading from a real Weyl contraction for Z=q Q + y Y."""
    a,b = y.real/2, y.imag/2
    z = [q+a,q-a,b,0,0,b,-b,-a,0,0]
    T, scalar, g = probe(z, (3*cos(angle),3*sin(angle),0))
    return (7*T-scalar)/g


def trial_rows(coefficients, eta, n, rho):
    """Forward calculation from the angular modes, independent of the decoder."""
    for i in range(n):
        s = 2*i/(n-1)-1
        # Boost into a transverse probe. In axes aligned with the transformed
        # ray, the argument ranges from s-gamma*rho to s+gamma*rho.
        profile = [(float(GAMMA)*rho)**j * sum(
            comb(k,j)*c*s**(k-j) for k,c in enumerate(coefficients) if k >= j)
            for j in range(len(coefficients))]
        pure = float(GAMMA)**4 * fsum(float(modes(m,l)[1])*(a.conjugate()*b).real
                      for m,a in enumerate(profile) for l,b in enumerate(profile))
        row = []
        for j in range(4):
            phi = j*pi/4
            base = area(eta,0j,phi)
            # The constant reference selects only the static degree-two
            # displacement. Its radial overlap relative to the constant
            # wave equals D[1,s^k]/D[1,1] from the mode calculation.
            cross = fsum(float(modes(0,k)[1]/modes(0,0)[1]) *
                         (area(eta,z,phi)-base-area(0,z,phi))
                         for k,z in enumerate(profile))
            row.append((rho**6 if rho else 1)*(base+pure+cross))
        yield row


def check_profiles():
    for m in range(11):
        for n in range(11):
            assert modes(m,n)[0] == kernel(m,n)
        assert modes(0,m)[0] == 6*moment(m)
        assert modes(0,m)[1] == 7*moment(m)
    assert moment(0) == 1 and moment(2) == Q(1,9) and moment(4) == Q(1,33)
    assert GAIN == 168*GAMMA**2*(GAMMA**2-1)

    # Opposite waves at t=0 agree up to a phase, with conjugate invariants.
    # This pair has a nonzero invariant and is not of Petrov type N.
    def pair(z):
        plus, minus = [1,-1,0,0,0,0,0,-1,0,0], [1,-1,0,0,0,0,0,1,0,0]
        def times_i(x):
            return [-v for v in x[5:]]+x[:5]
        def rotate(x, c):
            return [c.real*a+c.imag*b for a,b in zip(x,times_i(x))]
        wave = complex(cos(12*z),sin(12*z))
        return ([2*a+b for a,b in zip(plus,rotate(minus,wave))],
                [2*a+b for a,b in zip(rotate(plus,wave.conjugate()),minus)])
    for z in (-.77,-.13,0,.61):
        a,b = pair(z)
        for xyz in ((0,0,0),(2,-1,3),(3,2,-1),(-1,4,0)):
            aa, bb = probe(a,xyz), probe(b,xyz)
            assert all(abs(x-y) < 2e-10 for x,y in zip(aa,bb))

    # Non-affine profile 1+2is-2s^2-is^3 with |f(s)|^2=1+s^6.
    eta = Q(1,4)
    coeff = [1,2j,-2,-1j]
    target = 36*eta**2 + sum(modes(m,n)[0]*int((a.conjugate()*b).real)
                 for m,a in enumerate(coeff) for n,b in enumerate(coeff))
    print("121 exact profile pairings agree with the angular modes. Target:", target)
    prev = None
    for n in (9,17,33,65):
        rho = 1/(n-1)
        sigma = float(eta)*rho**8
        clean = list(trial_rows(coeff, float(eta), n, rho))
        recovered = recover_profile(clean,float(eta),rho)
        noisy = [[x+(sigma if j < 2 else -sigma) for j,x in enumerate(row)]
                 for row in clean]
        values = recover_profile(noisy,float(eta),rho)
        for i, value in enumerate(recovered):
            s = 2*i/(n-1)-1
            f = 1+2j*s-2*s*s-1j*s**3
            f2 = -4-6j*s
            exact = f+f2*(float(GAMMA)*rho)**2/18
            assert abs(value-exact) < 1e-12
            assert abs(values[i]-value+2*(1+1j)*rho**2/float(GAIN)) < 1e-12
        estimate = profile_entropy(values,float(eta))
        error = abs(estimate-float(target))
        delta = 10/(2*(n-1)**2)+10*float(GAMMA)**2*rho**2/18+2*sqrt(2)*rho**2/float(GAIN)
        assert 0 < error <= 6*delta*(2*sqrt(2)+delta)
        if prev is not None:
            assert 3.8 < prev/error < 4.1
        prev = error
        fixed = float(eta)/16**8
        alternate = [[x+(fixed if j < 2 else -fixed) for j,x in enumerate(row)]
                     for row in clean]
        alt = profile_entropy(recover_profile(alternate,float(eta),rho),float(eta))
        fixed_error = abs(alt-float(target))
        baseline = {9:(.296594,.294693), 17:(.075068,.075068),
                     33:(.018824,.050101), 65:(.004710,1.462719)}
        assert (round(error,6),round(fixed_error,6)) == baseline[n]
        print(f"  {n:2d} events, rho=1/{n-1:2d}, |error|={error:.9f}, "
              f"at fixed noise={fixed_error:.9f}")
    # A change in rest radius removes the pure wave in the four-reading mean.
    rows = list(trial_rows(coeff,float(eta),9,1/8))
    for i, row in enumerate(rows):
        s = 2*i/8-1
        g = [1+2j*s-2*s*s-1j*s**3, 2j-4*s-3j*s*s, -2-3j*s, -1j]
        scaled = [c*(float(GAMMA)/8)**j for j,c in enumerate(g)]
        rest = 36*float(eta)**2 + fsum(
            float(modes(m,l)[1])*(a.conjugate()*b).real
            for m,a in enumerate(scaled) for l,b in enumerate(scaled))
        calibration = 8**6*fsum(row)/4 - float(GAMMA)**4*rest
        assert abs(calibration-5427/32*float(eta)**2) < 1e-12
    # Unit and affine data also test the polynomial integration and rho=0 API.
    for n in (2,7,31):
        values = recover_profile(trial_rows([1,1j],float(eta),n,0),float(eta),0)
        exact = 36*eta**2 + modes(0,0)[0] + modes(1,1)[0]
        assert abs(profile_entropy(values,float(eta))-float(exact)) < 1e-12
        assert abs(curvature_pairing(values)) < 1e-11
    # A tent with one derivative jump -2 at zero has <g'',Tg> = -21/2.
    assert abs(curvature_pairing([0,1,0])+10.5) < 1e-12
    check_extrapolation()
    check_correction(coeff, float(eta), float(target))
    check_second_correction()


def check_extrapolation():
    """Exact cancellation on a cubic wave, using the area modes at rest."""
    # The normalized probe centered at s=0 sees the profile 1+s+s²+s³.
    a = [sum(modes(j,k)[1] for j in range(4) for k in range(4) if j+k == p)
         for p in range(7)]
    assert a[1::2] == [0,0,0] and all(a[::2])

    def evaluate(r):
        return sum(c*r**k for k,c in enumerate(a))

    for r in (Q(1,8),Q(1,16)):
        near, middle, far = (evaluate(l*r) for l in (1,2,3))
        two = (4*near-middle)/3
        three = (15*near-6*middle+far)/10
        assert two == a[0]-4*a[4]*r**4-20*a[6]*r**6
        assert three == a[0]+36*a[6]*r**6
        # Opposite deficit errors of magnitude r^6 attain the two-radius gain.
        noisy = (4*(near+1)-(middle-Q(1,64)))/3
        assert noisy-two == Q(257,192)
    print("Two and three radii: exact cancellation on cubic-wave area modes passed")


def check_correction(coeff, eta, target):
    """Compare finite estimates to polynomial ground truth before interpolation."""
    n = 1025
    published = {5:(.319398, .510183, .016699), 7:(.102230, .206103, .002659),
                 9:(.032460, .082529, .000434), 11:(.010287, .032938, .000081)}
    for exponent in published:
        sigma = 10.0**(-exponent)
        errors = []
        for power in (8,10):
            rho = (sigma/eta)**(1/power)
            tau2 = (float(GAMMA)*rho)**2
            noisy = [[x+(sigma if j < 2 else -sigma) for j,x in enumerate(row)]
                     for row in trial_rows(coeff,eta,n,rho)]
            values = recover_profile(noisy,eta,rho)
            direct = profile_entropy(values,eta)
            errors.append(abs(direct-target))
            # For this cubic g is explicit. Moving both derivatives back onto
            # this polynomial tests the diagonal jump and the sign separately.
            g = [1-4*tau2/18-2*(1+1j)*sigma/(float(GAIN)*eta*rho**6),
                 2j-6j*tau2/18,-2,-1j]
            def energy(a,b):
                return fsum(float(kernel(j,k))*(x.conjugate()*y).real
                            for j,x in enumerate(a) for k,y in enumerate(b))
            assert abs(direct-36*eta**2-energy(g,g)) < 2e-5
            assert abs(curvature_pairing(values)-energy([-4,-6j],g)) < 1e-4
            if power == 10:
                corrected = corrected_entropy(values,eta,rho)
                errors.append(abs(corrected-target))
                assert errors[-1] < min(errors[:-1])
        assert tuple(round(e,6) for e in errors) == published[exponent]
        print(f"  {n} events, sigma={sigma:.0e}, direct at 1/8, 1/10 and corrected:",
              *[f"{e:.9g}" for e in errors])


def check_spline():
    """Check joins, boundary conditions and stability for irregular thinning."""
    for n,delta in ((2,0.),(10,0.),(58,.009),(202,.001),(485,.00012)):
        x = [2*i/(n-1)-1 for i in range(n)]
        clean = [complex(cos(3*s),sin(3*s)) for s in x]
        data = [u+delta*(1j**i) for i,u in enumerate(clean)]
        knots,q,d = natural_spline(data,delta)
        assert knots[0] == -1 and knots[-1] == 1
        assert d[0][0] == 0 and abs(sum(d[-1])) < 1e-12
        h = max(2/(n-1),sqrt(delta))
        for i,(l,r) in enumerate(zip(knots,knots[1:])):
            assert h/2 <= r-l+1e-14 and r-l <= 5*h
            a,b,c,e = q[i]
            assert a == data[x.index(l)] and abs(sum(q[i])-data[x.index(r)]) < 1e-12
            assert abs(2*c/(r-l)**2-d[i][0]) < 1e-11
            assert abs((2*c+6*e)/(r-l)**2-sum(d[i])) < 1e-11
            if i:
                assert abs(d[i][0]-sum(d[i-1])) < 1e-11
                assert abs(b/(r-l)-slope) < 1e-11
            slope = (b+2*c+3*e)/(r-l)
            mid = (l+r)/2
            val = a+b/2+c/4+e/8
            assert abs(val-complex(cos(3*mid),sin(3*mid))) <= 30*h*h
            assert abs(d[i][0]) < 80


def check_second_correction():
    """Use a quartic to exercise the mixed term, which vanishes on cubics."""
    check_spline()
    assert moment(6) == Q(5,429)
    a2,a4 = moment(2)/2,moment(4)/24
    assert (a2,a4) == (Q(1,18),Q(1,792))
    # Exact coefficients of x=tau^2 in S2[P_tau f]-S[f] for f=1-2s²+s⁴.
    # Move derivatives onto polynomials instead of using the kernel jump.
    f = [1,0,-2,0,1]
    def derivative(v):
        return [i*(i-1)*v[i] for i in range(2,len(v))]
    def pair(u,v):
        return sum(x*y*kernel(i,j) for i,x in enumerate(u) for j,y in enumerate(v))
    g = [[comb(i+2*k,i)*moment(2*k)*f[i+2*k] for i in range(5-2*k)]
         for k in range(3)]
    d = list(map(derivative,g))
    bias = [-pair(f,f)]+[Q(0)]*6
    for i in range(3):
        for j in range(3):
            mixed,square = pair(derivative(d[i]),g[j]),pair(d[i],d[j])
            bias[i+j] += pair(g[i],g[j])
            bias[i+j+1] -= 2*a2*pair(d[i],g[j])
            bias[i+j+2] -= (2*a4-2*a2*a2)*mixed-a2*a2*square
    assert bias[:3] == [0,0,0] and bias[3] != 0
    assert pair(derivative(d[0]),f) and pair(d[0],d[0])
    # A single cell in v=(s+1)/2 checks the mixed form and jump independently.
    def local(p):
        return [sum(c*comb(i,j)*(-1)**(i-j)*2**j
                    for i,c in enumerate(p) if i>=j) for j in range(len(p))]
    expected = (pair(f,f), pair(d[0],f), pair(derivative(d[0]),f), pair(d[0],d[0]))
    got = spline_forms([-1,1],[local(f)],[local(d[0])])
    assert max(abs(x-float(y)) for x,y in zip(got,expected)) < 1e-9
    print("Exact quartic: zero quadratic and fourth-order bias, nonzero sixth order")

    n,eta = 1025,.25
    cubic = [1,2j,-2,-1j]
    for coeff,truth,errors in (
            (cubic,Q(23755,3276),(7.992858e-4,7.995334e-5,7.995459e-6,7.995438e-7)),
            (cubic+[1],Q(1345957,180180),(2.516446e-3,2.619361e-4,2.666912e-5,2.688972e-6))):
        assert truth == Q(9,4)+sum(modes(j,k)[0]*int((x.conjugate()*y).real)
                     for j,x in enumerate(coeff) for k,y in enumerate(coeff))
        for i,expected in enumerate(errors):
            sigma = 10.**(-5-2*i)
            rho = (sigma/eta)**(1/12)
            rows = [[x+(sigma if j < 2 else -sigma) for j,x in enumerate(row)]
                    for row in trial_rows(coeff,eta,n,rho)]
            values = recover_profile(rows,eta,rho)
            delta = 2*sqrt(2)*sigma/(float(GAIN)*eta*rho**6)
            assert len(natural_spline(values,delta)[0]) == (129,513,1025,1025)[i]
            first,second = [abs(v-float(truth)) for v in
                            twice_corrected_entropy(values,eta,rho,sigma)]
            if coeff == cubic:
                old = (.02924955,.006209347,.001328533,.0002853008)[i]
                assert abs(first-old) < 1e-6*old
            assert second < first and abs(second-expected) < 1e-6*expected
            print(f"  degree {len(coeff)-1}, sigma={sigma:.0e}, "
                  f"same spline at 1/12: {first:.8g} -> {second:.8g}")
