"""Recover the quartic and the finite entropy of an affine field from exact samples."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import sqrt


def check_velocities():
    # Harmonic quartics on q=(5,i,j,k) plus (q.q)^2. Each row for
    # a unit observer is the corresponding row divided by (q.q)^2.
    nodes = [(i,j,t-i-j) for t in range(5)
             for i in range(t+1) for j in range(t-i+1)]
    powers = [p for p in nodes if sum(p) in (3,4)]
    def laplacian_value(power,xyz,j):
        if j == 0:
            return xyz[0]**power[0]*xyz[1]**power[1]*xyz[2]**power[2]
        total = 0
        for a,p in enumerate(power):
            if p >= 2:
                r = list(power)
                r[a] -= 2
                total += p*(p-1)*laplacian_value(r,xyz,j-1)
        return total

    def row(xyz):
        from math import factorial
        r = [Q((25-sum(x*x for x in xyz))**2)]
        for p in powers:
            e = 4-sum(p)
            r.append(24*sum(Q(5**(2*j+e)*laplacian_value(p,xyz,j),
                           factorial(2*j+e)) for j in range(1+sum(p)//2)))
        return r

    cand = sample_nodes()
    # Pure electric Weyl curvature E=diag(1,-1,0), B=0. Form
    # C(a,q,b,q) in a Cartesian frame and contract with the metric.
    def datum(xyz):
        q = (5,)+xyz
        g = (-1,1,1,1)
        E = (0,1,-1,0)
        M = [[0]*4 for _ in q]
        for i in range(4):
            for j in range(i+1,4):
                z = E[i]+E[j]
                M[i][i] += z*q[j]**2
                M[j][j] += z*q[i]**2
                M[i][j] = M[j][i] = -z*q[i]*q[j]
        X = sum(g[i]*g[j]*M[i][j]**2 for i,j in product(range(4),repeat=2))
        return 14*X-16*(25-sum(x*x for x in xyz))**2

    # Interpolate the data and verify the invariant and unseen samples.
    A = [row(x)+[Q(datum(x))] for x in cand]
    m = len(A)
    assert m == 26 and all(len(r) == 27 for r in A)
    assert all(x.denominator == 1 for r in A for x in r)
    det = Q(1)
    for k in range(m):
        h = next(i for i in range(k,m) if A[i][k])
        if h != k:
            A[k],A[h] = A[h],A[k]
            det = -det
        p = A[k][k]
        det *= p
        A[k] = [x/p for x in A[k]]
        for i in range(m):
            if i != k and A[i][k]:
                A[i] = [x-A[i][k]*y for x,y in zip(A[i],A[k])]
    assert det.denominator == 1 and det % 101 == 8
    fit = [r[-1] for r in A]
    assert -8*fit[0] == 16
    for xyz in ((-2,1,-3),(1,-1,0),(0,0,-1),(-1,-1,2)):
        r = row(xyz)
        assert sum(x*y for x,y in zip(r,fit)) == datum(xyz)
        # 7 times Bel-Robinson, with the scalar part omitted.
        assert sum(x*y for x,y in zip(r[1:],fit[1:])) == datum(xyz)+2*r[0]
    # Transpose interpolation for the rest T_{0000} as a linear
    # functional of the 26 normalized leading area coefficients.
    rows = [row(x) for x in cand]
    P = [[x/r[0] for x in r] for r in rows]
    rhs = [Q(0)]+[v/7 for v in P[0][1:]]
    weights, = solve_exact(list(zip(*P)),[rhs])
    assert sum(weights) == 0 and sum(map(abs,weights)) == Q(37903,2520)
    print("26 velocities: determinant mod 101 = 8, reconstruction and error bound passed")
    check_gains()


def sample_nodes():
    return [(i,j,t-i-j) for t in range(5) for i in range(t+1)
            for j in range(t-i+1)
            if t < 4 or i == 0 or (i,j) == (1,0)]


def spread_nodes():
    """Spatial numerators of the recommended velocities, with denominator 5."""
    return [
        (-3,-1,-2), (-3,-1,1), (-3,1,-1), (-3,2,0), (-2,-1,3), (-2,1,1),
        (-1,-2,-3), (-1,-2,-2), (-1,1,-1), (-1,2,3), (-1,3,0), (-1,3,2),
        (0,-4,0), (0,-2,2), (0,2,2), (0,3,-2), (1,-3,1), (1,-2,-1),
        (1,-1,-3), (1,-1,3), (2,-1,-3), (2,1,0), (2,1,1), (3,-2,0),
        (3,2,1), (4,0,0),
    ]


def design(r):
    """Row for Re(z:z), then diag, real and imaginary upper triangle of v v*."""
    def val(v):
        T,_,g = probe(v,r)
        return Q(7*T,g)
    basis = [[int(i==j) for j in range(10)] for i in range(10)]
    pairs = list(combinations(range(5), 2))
    d = list(map(val,basis[:5]))
    h = [val(add(basis[i],basis[j]))-d[i]-d[j] for i,j in pairs]
    k = [val(add(basis[i],basis[j+5],-1))-d[i]-d[j] for i,j in pairs]
    return [-1]+d+h+k


def check_gains():
    """Invert exactly and bound each output for unit componentwise noise."""
    unit = [[int(i==j) for j in range(26)] for i in range(26)]
    t0 = [x/7 for x in design((0,0,0))[1:]]
    for nodes, expected in (
        (sample_nodes(), (15.040873, 110.811726, 110.811726, 234.570065)),
        (spread_nodes(), (.079190, .451596, 1.899297, 1.484759)),
    ):
        assert max(sum(i*i for i in v) for v in nodes) == 16
        rows = [design(r) for r in nodes]
        inv = solve_exact(list(zip(*rows)),unit)
        assert [[sum(x*y for x,y in zip(row,col)) for col in zip(*rows)]
                for row in inv] == unit
        assert all(sum(row) == 0 for row in inv[1:])
        weights = [sum(x*y for x,y in zip(t0,col)) for col in zip(*inv[1:])]
        gains = [sum(map(abs,row)) for row in inv]
        frob2 = sum(n*g*g for n,g in zip([1]*5+[2]*20,gains[1:]))
        values = (sum(map(abs,weights)), max(gains[1:]), max(gains), sqrt(frob2))
        assert tuple(round(float(x),6) for x in values) == expected
        if nodes == spread_nodes():
            assert gains.index(max(gains)) == 0 and frob2 < Q(1485,1000)**2
        else:
            assert values[0] == Q(37903,2520) and frob2 < Q(234571,1000)**2
        print("  rest, products, full, Frobenius bound:", *map(float,values))


def solve_exact(A, columns):
    # Full column rank. Extra rows, if present, must be consistent.
    m,n = len(A),len(A[0])
    B = [list(map(Q,r))+[Q(c[i]) for c in columns] for i,r in enumerate(A)]
    for k in range(n):
        h = next(i for i in range(k,m) if B[i][k])
        B[k],B[h] = B[h],B[k]
        B[k] = [x/B[k][k] for x in B[k]]
        for i in range(m):
            if k != i and B[i][k]:
                B[i] = [x-B[i][k]*y for x,y in zip(B[i],B[k])]
    assert all(not any(r) for r in B[n:])
    return [list(z) for z in zip(*(r[n:] for r in B[:n]))]


# A field is ten reals: five E components and five B components.
# Within either block the order is 11,22,12,13,23.
def stf(y):
    a,b,c,d,e = y
    return [[a,c,d],[c,b,e],[d,e,-a-b]]


def add(a,b,t=1):
    return [x+t*y for x,y in zip(a,b)]


def times_i(a):
    return [-v for v in a[5:]]+a[:5]


def norm(a):
    return sum(x*x for b in (a[:5],a[5:]) for row in stf(b) for x in row)

idx = range(3)
triples = list(product(idx,repeat=2))


def probe(z,xyz,t=5):
    # q=(t,x,y,w), K v = (x,y,w) cross v. Compute C(a,q,b,q).
    E,B = stf(z[:5]),stf(z[5:])
    x,y,w = xyz
    K = [[0,-w,y],[w,0,-x],[-y,x,0]]
    def mv(M,v):
        return [sum(r*s for r,s in zip(row,v)) for row in M]
    Ex,Bx = mv(E,xyz),mv(B,xyz)
    a00 = sum(x*y for x,y in zip(Ex,xyz))
    a0i = add(mv(K,Bx),Ex,-t)
    KB = [mv(B,k) for k in K]
    KE = [mv(E,k) for k in K]
    aij = [t*t*E[i][j]-t*(KB[i][j]+KB[j][i])
           -sum(u*v for u,v in zip(KE[i],K[j])) for i,j in triples]
    X = a00**2-2*sum(x*x for x in a0i)+sum(x*x for x in aij)
    I8 = sum(E[i][j]**2-B[i][j]**2 for i,j in triples)
    g = (t*t-x*x-y*y-w*w)**2
    return 2*X-g*I8,g*I8,g


def residual(w):
    # Vacuum equations for a jet ordered by t,x,y,z.
    def divcurl(t):
        D = [stf(z) for z in t]
        div = [sum(D[i][i][j] for i in idx) for j in idx]
        curl = [D[(i+1)%3][(i+2)%3][j]-D[(i+2)%3][(i+1)%3][j]
                for i,j in triples]
        return div,curl
    dE,cE = divcurl([v[:5] for v in w[1:]])
    dB,cB = divcurl([v[5:] for v in w[1:]])
    dtE = sum(stf(w[0][:5]),[])
    dtB = sum(stf(w[0][5:]),[])
    return dE+dB+add(dtE,cB)+add(dtB,cE,-1)


def check_sharp_count():
    """Unnormalized quartics and the 16-by-16 minor in the sampling proof."""
    e = [1,-1,0,0,0]
    b = [1,0,0,0,0]
    plus, minus = e+b, e+[-x for x in b]
    steps = [[int(i==j) for j in range(10)] for i in range(10)]

    def F(v,xyz):
        T,scalar,_ = probe(v,xyz,4)
        return 7*T-scalar

    def gradient(v,xyz):
        # The centered difference of this quadratic form is exact.
        return [Q(F(add(v,h),xyz)-F(add(v,h,-1),xyz),2) for h in steps]

    # Degree at most four separately in x,y,z. This grid checks the identity
    # at q^0=4 and hence, by homogeneity, for arbitrary q^0.
    for x,y,z in product(range(-2,3),repeat=3):
        q = (x,y,z)
        assert F(plus,q)-F(minus,q) == -672*4*x*y*z
    T1,I1,g = probe(plus,(1,1,1),4)
    T2,I2,_ = probe(minus,(1,1,1),4)
    assert I1 == I2 == 0 and Q(6*(T1-T2),g) == Q(-2304,169)

    nodes = [(0,0,0),(-1,0,0),(0,-1,0),(0,0,-1),(0,0,1),(0,1,0),
             (1,0,0),(-1,-1,0),(-1,0,-1),(-1,0,1),(0,-1,-1),(0,-1,1),
             (0,1,-1),(-2,-1,0),(-2,0,-1),(0,-2,-1)]
    columns = list(range(1,11))+[13,14,15,18,19,20]
    rows = []
    for q in nodes:
        assert sum(x*x for x in q)<16 and F(plus,q)==F(minus,q)
        d = gradient(plus,q)+[-x for x in gradient(minus,q)]
        assert all(x.denominator==1 for x in d)
        rows.append([int(d[j-1]) for j in columns])

    # Work in the prime field. A nonzero residue proves full rank over R.
    det = 1
    for j in range(16):
        k = next(i for i in range(j,16) if rows[i][j]%101)
        if k != j:
            rows[j],rows[k] = rows[k],rows[j]
            det = -det
        pivot = rows[j][j]
        det = det*pivot % 101
        for i in range(j+1,16):
            c = rows[i][j]*pow(pivot,-1,101) % 101
            rows[i] = [(a-c*b)%101 for a,b in zip(rows[i],rows[j])]
    assert det == 57
    print("16 velocities: Jacobian minor mod 101 = 57, target entropy difference -2304/169")


def check_spherical():
    """Exact spherical jets, contracted through the real Weyl tensor."""
    def jet(w,sign):
        # Meridian y=0, r=t=1. Assemble m and its w derivative as real pairs.
        n = [Q(2*w,1+w*w),0,Q(1-w*w,1+w*w)]
        m = ([1-w*w,0,-2*w],[0,-1-w*w,0])
        dm = ([-2*w,0,-2],[0,-2*w,0])

        def symmetric(a,b):
            def entry(i,j):
                return (a[0][i]*b[0][j]-a[1][i]*b[1][j],
                        a[0][i]*b[1][j]+a[1][i]*b[0][j])
            def component(k,i,j):
                return Q(entry(i,j)[k]+entry(j,i)[k],16)
            for k in (0,1):
                assert sum(component(k,i,i) for i in idx) == 0
            return [component(k,i,j) for k in (0,1)
                    for i,j in ((0,0),(1,1),(0,1),(0,2),(1,2))]

        A = symmetric(m,m)           # m tensor m / 8
        Aw = [2*x for x in symmetric(dm,m)]
        dt = [sign*x for x in times_i(A)]
        data = [dt]
        for j in idx:
            # dr = n_j, dw = m_j/2 and ds = -n_j.
            spatial = [Q(m[0][j],2)*x+Q(m[1][j],2)*y for x,y in zip(Aw,times_i(Aw))]
            data.append(add(spatial,add(A,dt),-n[j]))
        assert not any(residual(data))
        return data

    def rate(d,q):
        # The Bel–Robinson density of d_q Z gives ||d_u Z'||^2
        # after dividing by (-q^2)^3. This avoids the complex boost matrix.
        t,x,y,z = q
        length = t*t-x*x-y*y-z*z
        assert length > 0
        dq = [sum(a*b for a,b in zip(q,col)) for col in zip(*d)]
        T,scalar,g = probe(dq,(x,y,z),t)
        assert scalar == 0 and g == length**2
        return Q(T,length**3)

    for w in (0,-1,1,2):
        plus,minus = jet(w,1),jet(w,-1)
        for k in range(-3,4):
            q = (4,0,0,k)
            assert rate(plus,q) == rate(minus,q)
            if w == 1:
                q = (4,0,k,0)
                assert rate(plus,q)-rate(minus,q) == Q(-8*k*4**5,(16-k*k)**3)
    q = (5,0,3,0)
    a,b = [rate(jet(1,sign),q) for sign in (1,-1)]
    assert (a,b) == (Q(12325,4096),Q(87325,4096))
    assert -Q(4,15)*(a-b) == Q(625,128)
    assert -Q(107,315)*(a-b) == Q(66875,10752)
    print("Spherical waves: axial agreement and transverse entropy coefficient 625/128")


def check_finite_ball():
    # Dimensionless lengths in units of L0, curvature in units of a.
    pairs = list(combinations(range(5), 2))

    def leading(z,r):
        T,scalar,g = probe(z,r)
        return Q(7*T-scalar,g)

    def reconstruct(data):
        # No access to the generating displacement or its derivatives.
        M = solve_exact(list(map(design,sample_nodes())),data)
        assert M[0][1] == 1
        def col(r):
            re,im = r[1:6],5*[Q(0)]
            for k,(i,j) in enumerate(pairs):
                if i == 0:
                    re[j],im[j] = r[6+k],-r[16+k]
            return re+im
        z = col(M[0])
        jet = []
        for j in range(4):
            dr = [v/2 for v in add(M[2*j+1],M[2*j+2],-1)]
            jet.append(add(col(dr),z,-dr[1]/2))
        rhs = [-x for x in residual(jet)]
        columns = [residual([times_i(z) if k == j else [0]*10 for k in range(4)])
                   for j in range(4)]
        beta, = solve_exact(list(zip(*columns)),[rhs])
        recovered = [add(v,times_i(z),b) for v,b in zip(jet,beta)]
        assert not any(residual(recovered))
        return z,recovered,beta

    center = [1,1,0,0,0]+[0]*5
    a = [0,0,1,0,0,1,-1,0,0,0]   # i m_3 m_3
    b = [0,1,0,0,1,0,1,0,0,-1]   # (1+i) m_1 m_1
    truth = [add(a,b),[-v for v in b],[0]*10,[-v for v in a]]
    assert not any(residual(truth))
    events = [center]+[add(center,v,t) for v in truth for t in (1,-1)]
    samples = [[leading(z,r) for r in sample_nodes()] for z in events]
    data = list(zip(*samples))
    nodes = sample_nodes()
    assert list(data[nodes.index((0,0,0))])==[36,140,68,56,128,36,36,64,64]
    assert [32*v for v in data[nodes.index((0,0,3))]]==[
        1152,6643,4339,4375,6679,1152,1152,1208,1208]
    z,jet,beta = reconstruct(samples)
    assert beta == [1,0,0,-1] and z == center and jet == truth
    U = norm(z)
    T = norm(jet[0])
    G = sum(norm(v) for v in jet[1:])
    assert (U,T,G) == (6,10,12)
    total = 6*U+(8*G-2*T)/15
    # Independent angular check of the cubic term. Spatial derivatives
    # give P_ijk = d_(i Z_jk), with unit-weight symmetrization.
    def sym_norm(ds):
        return sum(Q(ds[i][j][k]+ds[j][k][i]+ds[k][i][j],3)**2
                   for i,j,k in product(idx,repeat=3))
    P = sum(sym_norm([stf(x[i:i+5]) for x in truth[1:]]) for i in (0,5))
    direct = 6*norm(center)+Q(2,9)*norm(truth[0])+Q(8,15)*P
    assert total == direct == Q(616,15)
    print("234 area samples: phase gradient",list(map(int,beta)),
          "and normalized finite entropy",total)


def check_next_terms():
    # Project (1-cos(theta)^2) exp(2i phi) and its first spatial jet.
    def moment(k):
        return sum(Q(c,2*(j+k)+1) for j,c in enumerate([1,-2,1]))
    def angular(l):
        L = l*(l+1)
        return 2520*4*moment(l-2)/(16*L*(L-2))
    def gradient(l,p,q):
        return Q(p*q+l*(l+1),(p+q+1)*(p+q+3))+Q(1,p+q+3)
    a2,a3 = angular(2),angular(3)
    c = moment(1)/moment(0)/2
    assert (a2,a3,c)==(14,Q(2,5),Q(1,14))
    S1 = a2/63+a3*gradient(3,3,3)
    S2 = 2*a2*c*gradient(2,2,4)
    D1 = S1+(a3/9+a2/441)/2
    D2 = S2+a2*c/9
    assert [315*x for x in (D1,D2,S1,S2)] == [138,245,126,210]
    print("Plane-wave area and entropy coefficients passed")
