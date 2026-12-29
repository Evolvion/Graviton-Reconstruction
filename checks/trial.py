"""Two tilted patches from leading and finite areas. Run as python3 -B -m checks.trial.

The forward model uses Lorentz boosts. The inverse uses a separate Cartesian
Weyl contraction, a discrete Neumann projection, column-wise curl evolution,
phase matching, and scalar harmonics on the target. Requires NumPy.
"""
from functools import lru_cache
from itertools import combinations, product
from math import factorial, pi, sqrt

import numpy as np

from checks.null import area_series, blind_frequencies
from checks.profiles import GAIN, kernel, modes
from checks.reconstruction import design, sample_nodes, spread_nodes

AXES = np.eye(3)
COMP = ([0, 1, 0, 0, 1], [0, 1, 1, 2, 2])
PAIRS = list(combinations(range(5), 2))
HALF = 2.25
CENTERS = (-.5*AXES[0], .5*AXES[0])
NORMALS = (np.zeros(3), .6*AXES[0], .6*AXES[1])


def matrix(v):
    """Five coordinates to a trace-free symmetric matrix."""
    a, b, d, e, f = np.moveaxis(v, -1, 0)
    return np.stack((a,d,e,d,b,f,e,f,-a-b), axis=-1).reshape(v.shape[:-1]+(3,3))


def boost(velocity):
    x, y, z = velocity
    gamma = (1-velocity@velocity)**(-.5)
    cross = np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
    return (gamma*(np.eye(3)+1j*cross)
            - gamma**2/(gamma+1)*np.outer(velocity,velocity))


# Synthetic packet on the collar. The decoder below uses none of its parameters.
Q = np.diag([1., 1., -2.])
DYADS = np.array([AXES[(i+1)%3]-1j*AXES[(i+2)%3] for i in range(3)])
WAVES = DYADS[:,:,None]*DYADS[:,None,:]/2
LINEAR = np.array([.18+.1j, .25j, .2j])
QUAD = .08


def wave(t, x):
    s = np.asarray(t)[..., None]-x
    a = s*LINEAR
    a[...,2] += QUAD*s[...,2]**2
    return Q+np.einsum("...a,aij->...ij",a,WAVES)


def exact_target():
    # The affine part is exact to second order in radius. The quadratic
    # wave is orthogonal to Q by axial symmetry and to linear terms by parity.
    time = np.einsum("a,aij->ij",LINEAR,WAVES)
    return (36+(8*np.vdot(LINEAR,LINEAR).real-2*np.vdot(time,time).real)/15
            +QUAD**2*float(kernel(2,2)))


def synthesize(nodes):
    """Return an oracle that computes all the unit-velocity leading readings."""
    frame = np.array([boost(np.array(u)/5) for u in nodes])
    columns = frame[:,None] @ matrix(np.eye(5)) @ frame[:,None].transpose(0,1,3,2)
    forms = 7*np.einsum("uaij,ubij->uab",columns.conj(),columns)

    def read(t,x):
        z = wave(t,x)
        v = z[...,COMP[0],COMP[1]]
        norm = np.einsum("...a,uab,...b->...u",v.conj(),forms,v).real
        return norm - np.einsum("...ij,...ij->...",z,z).real[...,None]
    return read


@lru_cache(None)
def inverse(nodes):
    return np.linalg.inv(np.array([design(u) for u in nodes],dtype=float))[1:]


def fit(readings, inv):
    v = readings @ inv.T
    result = np.zeros(v.shape[:-1]+(5,5),dtype=complex)
    result[...,range(5),range(5)] = v[...,:5]
    for k,(i,j) in enumerate(PAIRS):
        result[...,i,j] = v[...,5+k]+1j*v[...,15+k]
        result[...,j,i] = result[...,i,j].conj()
    return result


def frame_map(v):
    O = boost(v)
    return (O @ matrix(np.eye(5)) @ O.T)[:,COMP[0],COMP[1]].T


def select(M):
    """Decide the frame and phase chart from the center readings alone."""
    def score(velocity):
        R = frame_map(velocity)
        Mw = R @ M @ R.conj().T
        basis = matrix(np.eye(5))
        gram = np.einsum("aij,bik,ba->jk",basis,basis,Mw).real
        return np.linalg.eigvalsh(gram)[0], int(np.argmax(Mw.diagonal().real))
    choices = list(map(score,NORMALS))
    w = int(np.argmax([g for g,_ in choices]))
    assert choices[w][0] > 0
    return w, choices[w][1]


def phase_projection(b, h):
    """Least squares on edges with trapezoidal transverse weights.

    Diagonalize the weighted path Laplacian by cosines, with zero mean.
    Half weights at end nodes apply separately in each coordinate.
    """
    m = b.shape[0]-1
    k = np.arange(m+1)
    w = np.ones(m+1)
    w[[0,-1]] = .5
    basis = np.cos(pi*np.outer(k,k)/m)*np.sqrt(2*w/m)
    lam = 4*np.sin(.5*pi*k/m)**2
    eig = lam[:,None,None]+lam[None,:,None]+lam[None,None,:]
    eig[0,0,0] = np.inf
    rhs = np.zeros(b.shape[:-1])

    def transform(a, T, j):
        return np.moveaxis(np.moveaxis(a,j,-1) @ T.T,-1,j)

    for j in range(3):
        data = np.moveaxis(b[...,j],j,-1)
        edge = h*(data[...,:-1]+data[...,1:])/2
        r = np.moveaxis(rhs,j,-1)
        r[...,1:] += edge/w[1:]
        r[...,:-1] -= edge/w[:-1]
    for j in range(3):
        rhs = transform(rhs,basis.T*w,j)
    rhs /= eig
    for j in range(3):
        rhs = transform(rhs,basis,j)
    return rhs


def lift(M, velocity, pivot, h):
    R = frame_map(velocity)
    col = R @ (M @ R[pivot].conj())[...,None]
    col = col[...,0]
    assert col[...,pivot].real.min() > 0
    phi = matrix(col/np.sqrt(col[...,pivot,None].real))
    div = sum(np.gradient(phi[...,j,:],h,axis=j,edge_order=2) for j in range(3))
    adj = phi.conj().swapaxes(-1,-2)
    gram = (adj @ phi).real
    rhs = (adj @ (1j*div)[...,None]).real
    b = np.linalg.solve(gram,rhs)[...,0]
    chi = phase_projection(b,h)
    return phi*np.exp(1j*chi)[...,None,None]


def transfer(field, velocity, h):
    """Evolve to t'=-v.x' in the selected coordinates, then undo the boost.

    Extend outside the cube by odd reflection of differences from each face,
    smoothly tapered to zero. No point used on the base requires exterior data
    in the continuum. For each k, exp(-t k cross) fixes the longitudinal part.
    """
    if not np.any(velocity):
        return field
    axis = int(velocity.argmax())
    m = len(field)-1
    pad = m//4
    box = np.pad(field,[(pad,pad)]*3+[(0,0)]*2,mode="reflect",reflect_type="odd")
    n = m+2*pad
    r = np.maximum(0,(abs(np.arange(n)-n/2)-m/2)/pad)
    window = 1-r**3*(10-15*r+6*r*r)
    box = box[:-1,:-1,:-1].copy()
    for j in range(3):
        np.moveaxis(box,j,-1)[:] *= window
    F = np.fft.fftn(box,axes=(0,1,2),norm="forward")
    del box
    freq = 2*pi*np.fft.fftfreq(n,h)
    k = np.stack(np.meshgrid(freq,freq,freq,indexing="ij"),axis=-1)
    omega = np.linalg.norm(k,axis=-1)
    k /= np.where(omega==0,1,omega)[...,None]
    parallel = k[...,None]*np.einsum("...i,...ij->...j",k,F)[...,None,:]
    cross = np.cross(k[...,None],F,axis=-2)
    F -= parallel
    proj, rot, ortho = [np.moveaxis(a,axis,0) for a in (parallel,cross,F)]
    omega = np.moveaxis(omega,axis,0)
    result = np.empty_like(field)
    planes = np.moveaxis(result,axis,0)
    O = boost(velocity)
    for i in range(m+1):
        phase = np.exp(1j*freq*h*(i+pad))
        angle = -velocity[axis]*(i-m/2)*h*omega
        a = np.einsum("i,ijkab->jkab",phase,proj)
        for A, coeff in ((ortho,np.cos(angle)),(rot,-np.sin(angle))):
            a += np.einsum("ijk,ijkab->jkab",phase[:,None,None]*coeff,A)
        plane = np.fft.ifftn(a,axes=(0,1),norm="forward")
        planes[i] = O.T @ plane[pad:pad+m+1,pad:pad+m+1] @ O
    return result


def interpolate(a,y):
    i = np.clip(np.floor(y).astype(int),0,len(a)-2)
    u = y-i
    assert u.min() > -1e-10 and u.max() < 1+1e-10
    result = np.zeros(y.shape[:-1]+(3,3),complex)
    for bit in product((0,1),repeat=3):
        w = np.prod(np.where(bit,u,1-u),axis=-1)
        result += w[...,None,None]*a[tuple(np.moveaxis(i+bit,-1,0))]
    return result


class Ball:
    """Numerical version of the slice norm, with a spherical harmonic cutoff."""
    def __init__(self, nr=20, nmu=22, nphi=48, cutoff=10):
        self.r, self.dr = np.polynomial.legendre.leggauss(nr)
        self.r = (self.r+1)/2
        self.dr /= 2
        mu, weights = np.polynomial.legendre.leggauss(nmu)
        mu = np.repeat(mu,nphi)
        weights = np.repeat(weights*2*pi/nphi,nphi)
        sn = np.sqrt(1-mu**2)
        phi = np.tile(np.arange(nphi)*2*pi/nphi,nmu)
        c,s = np.cos(phi), np.sin(phi)
        self.nu = np.column_stack([sn*c,sn*s,mu])
        self.theta = np.column_stack([mu*c,mu*s,-sn])
        self.phi = np.column_stack([-s,c,0*mu])
        self.x = self.r[:,None,None]*self.nu
        self.weights = self.r[:,None]**2*self.dr[:,None]*weights
        y, dy, dp, degrees = [], [], [], []
        P = np.ones_like(mu)
        for k in range(cutoff+1):
            if k:
                P *= -(2*k-1)*sn
            prev, cur = np.zeros_like(mu), P
            for ell in range(k,cutoff+1):
                if ell >= 2:
                    norm = sqrt((2*ell+1)*factorial(ell-k)/(4*pi*factorial(ell+k)))
                    for m in ((-k,k) if k else (0,)):
                        factor = norm*weights*np.exp(-1j*m*phi)
                        y.append(factor*cur)
                        dy.append(factor*(ell*mu*cur-(ell+k)*prev)/sn)
                        dp.append(-1j*m*y[-1]/sn)
                        degrees.append(ell*(ell+1))
                prev, cur = cur, ((2*ell+1)*mu*cur-(ell+k)*prev)/(ell-k+1)
        self.y, self.dy, self.dp = (np.array(a).T for a in (y,dy,dp))
        self.L = np.array(degrees)

    def entropy(self,z):
        radial = np.einsum("rnij,nj->rni",z,self.nu)
        f, vt, vp = (np.einsum("rni,ni->rn",radial,u)
                     for u in (self.nu,self.theta,self.phi))
        a = f @ self.y
        b = a-vt @ self.dy-vp @ self.dp
        c = vp @ self.dy-vt @ self.dp
        L, r = self.L, self.r[:,None]
        energy = ((1-r*r)/2*(abs(c)**2+abs(b)**2+L*abs(a)**2)
                  +r*r*abs(a)**2)
        return float(2520/pi*np.sum(self.dr[:,None]*r**4*energy/(4*L*(L-2))))


def area_quadrature(ball, node, s, rho):
    """Normalized deficit of the quadratic test field in the observer frame."""
    v = np.asarray(node)/5
    gamma = (1-v@v)**(-.5)
    O = boost(v)
    spatial = AXES + gamma**2/(gamma+1)*np.outer(v,v)
    # Choose the representative event (0,-s). The solution depends only on s.
    t = rho*gamma*(ball.x @ v)
    x = rho*(ball.x @ spatial)-s
    z = O @ wave(t,x) @ O.T
    slopes = np.broadcast_to(LINEAR,x.shape).copy()
    slopes[...,2] += 2*QUAD*(t-x[...,2])
    vel = rho*gamma*(1-v)*slopes
    dz = O @ np.einsum("...a,aij->...ij",vel,WAVES) @ O.T
    r,L = ball.r[:,None],ball.L
    def displacement(a):
        f = np.einsum("rnij,ni,nj->rn",a,ball.nu,ball.nu)
        return r**2*(f @ ball.y)/(2*np.sqrt(L*(L-2)))
    magnetic = displacement(z.imag)
    # dz is affine. Each surviving harmonic of the scalar velocity has r^ell.
    primitive = -displacement(dz.real)/(2+np.sqrt(1+4*L))
    gap = np.sum(ball.dr[:,None]*(r**2*abs(magnetic)**2+r**4*abs(primitive)**2))
    return ball.entropy(z)+2520/pi*gap


def circular_checks():
    """Compare the frequency formulas to full finite areas in four frames."""
    # At the multiplier zeros, project on Legendre polynomials through
    # degree 40, independently of the boosted fields below.
    t,w = np.polynomial.legendre.leggauss(96)
    basis = np.polynomial.legendre.legvander(t,40)
    def entropy(x):
        return 3/16*np.dot(w,(1-t)**7*np.cos(x*(1+t)))
    def deficit(x):
        r = (1+t)/2
        j = (np.exp(1j*x*r[:,None]*t)*w) @ basis/2
        powers = abs(j)**2
        weights = 2*np.arange(41)+1
        assert np.max(abs(powers@weights-1)) < 1e-12
        g = (powers[:,2:-1]+powers[:,3:]) @ weights[2:-1]
        h = 2*powers.sum(axis=1)+4*powers[:,1]+3*powers[:,2]
        assert np.max(abs(g+h-2)) < 1e-11
        return entropy(x)+315/(2*x**4)*np.dot(w,r*r*g)

    tau,gamma = .25,1.25
    rho = tau/gamma
    ball = Ball(22,27,56,20)
    r = ball.r[:,None]
    degrees,index = np.unique(ball.L,return_inverse=True)
    ell = (np.sqrt(1+4*degrees)-1)/2
    # Interpolate radial modes in a Legendre basis. Integrate their values
    # at ru against -u^(ell+2) on [0,1] to get the velocity primitive.
    poly = np.polynomial.legendre.legvander(2*(r*r.T)-1,len(r)-1)
    inv = np.linalg.inv(np.polynomial.legendre.legvander(2*ball.r-1,len(r)-1))
    primitive = -np.einsum("ijk,jl->lik",poly,ball.dr[:,None]*r**(ell+2)) @ inv
    def displacement(a):
        f = np.einsum("rnij,ni,nj->rn",a,ball.nu,ball.nu)
        return r**2*(f @ ball.y)/(2*np.sqrt(ball.L*(ball.L-2)))
    def full_area(phi,s,eta,k,b):
        v = .6*np.array([np.cos(phi),np.sin(phi),0])
        O = boost(v)
        coord = s+rho*(gamma*(ball.x @ v)-ball.x[...,2])
        f = b*np.exp(1j*k*coord)
        wave_part = f[...,None,None]*(O @ WAVES[2] @ O.T)
        field = eta*(O @ Q @ O.T)+wave_part
        magnetic = displacement(field.imag)
        electric = displacement((1j*k*tau*wave_part).real)
        prim = np.einsum("kij,jk->ik",primitive[index],electric)
        gap = np.sum(ball.dr[:,None]*(r**2*abs(magnetic)**2+r**4*abs(prim)**2))
        return ball.entropy(field)+2520/pi*gap

    amplitude = .005
    blind = [(z/tau,amplitude*tau**2/sqrt(deficit(z))) for z in blind_frequencies()]
    split = abs(sum(sign*b*b*entropy(k) for (k,b),sign in zip(blind,(1,-1))))
    assert abs(split-3.8659472e-10) < 1e-16
    assert max(k*k*b for k,b in blind) < 1
    # Test the noise argument with sigma above eta^7.
    eta,nu = .01,rho**12
    sigma = eta*nu
    assert sigma > eta**7
    # At x near 1/16, dividing the small Legendre sum by x**4 amplifies
    # roundoff. Use the same rational coefficients as the Figure 1 check.
    # full_area still integrates the boosted field independently.
    low = [(k,sqrt(7/area_series(tau*k))) for k in (.25,.25+nu/(100*rho**6))]
    target = [b*b*entropy(k) for k,b in low]
    assert target[0]-target[1] > .001*np.sqrt(nu)
    error = low_error = noise = 0.
    for i in range(4):
        phi = i*pi/4
        ref = full_area(phi,0.,eta,0.,0.)
        for s in (-1.,0.,.273,1.):
            a,c = [full_area(phi,s,eta,k,b) for k,b in blind]
            error = max(error,abs(a-c),abs(a-ref-gamma**4*amplitude**2*tau**4))
            readings = []
            for k,b in low:
                m = 35/32*np.dot(w,(1-t*t)**3*np.cos(k*tau*t))
                predicted = ref+7*gamma**4-float(GAIN)/2*eta*b*m*np.cos(k*s-2*phi)
                actual = full_area(phi,s,eta,k,b)
                residual = abs(actual-predicted)
                assert residual < 5e-11, (phi,s,k,residual)
                low_error = max(low_error,residual)
                readings.append(actual)
            noise = max(noise,rho**6*abs(readings[0]-readings[1]))
    assert error < 1e-12 and noise < 2*sigma
    print(f"Four-frame quadrature: blind pair residual {error:.3g}, "
          f"entropy split {split:.8g}, low-frequency residual {low_error:.3g}, "
          f"input difference {noise/sigma:.4g} sigma")


def finite_oracle(nodes):
    """Build the exact polynomial in radius by quadrature in the forward model."""
    read = synthesize(nodes)
    small,large = Ball(6,8,16,4),Ball(9,12,24,6)
    def integrate(s,r,ball=small):
        return np.array([area_quadrature(ball,u,s,r) for u in nodes])
    zero = np.zeros(3)
    def extra(s,r=1.):
        return integrate(s,r)-read(0.,-s)
    # A^rho-A^0 = rho^2*(c0+c.s+d*s3^2) + rho^4*e by degree and parity.
    r1 = extra(zero)
    e = (extra(zero,2)-4*r1)/12
    c0 = r1-e
    c = np.array([extra(x)-r1 for x in AXES])
    d = (c[2]+extra(-AXES[2])-r1)/2
    c[2] -= d
    # The pure quadratic wave alone generates the highest-order coefficient.
    v = np.array(nodes)/5
    factor = (1-v[:,2])/np.sqrt(1-(v*v).sum(axis=1))
    analytic = QUAD**2*factor**8*float(modes(2,2)[1])
    assert np.max(abs(e-analytic)) < 2e-11
    def normalized(t,x,r):
        s = np.asarray(t)[...,None]-x
        return read(t,x)+r*r*(c0+s@c+s[...,2,None]**2*d+r*r*e)
    for s,r in ((np.array([.36,-.51,1.3]),0.),(np.array([-2.2,1.4,.91]),.34)):
        direct = integrate(s,r)
        assert np.max(abs(direct-integrate(s,r,large))) < 2e-10
        assert np.max(abs(direct-normalized(0.,-s,r))) < 2e-10
    return lambda t,x,r: r**6*normalized(t,x,r)


def reconstruct(data, nodes, m, ball):
    """Only center readings, selected cube arrays and the planned geometry enter."""
    inv = inverse(tuple(nodes))
    values, choices = [], []
    h = 2*HALF/m
    line = np.linspace(-HALF,HALF,m+1)
    cube = np.stack(np.meshgrid(line,line,line,indexing="ij"),axis=-1)
    for center in CENTERS:
        w, pivot = select(fit(data(0.,center),inv))
        choices.append(w)
        v = NORMALS[w]
        gamma = 1/sqrt(1-v@v)
        spatial = np.eye(3)+gamma**2/(gamma+1)*np.outer(v,v)
        t = gamma*(cube @ v)
        x = cube @ spatial+center
        z = lift(fit(data(t,x),inv),v,pivot,h)
        z = transfer(z,v,h)
        y = (ball.x-center) @ spatial
        values.append(interpolate(z,(y+HALF)/h))
    left, right = values
    x = ball.x[...,0]
    weight = np.clip(.5+2*x,0,1)
    inner = np.einsum("rn,rnij,rnij->",ball.weights*(abs(x)<.25),right.conj(),left)
    assert abs(inner) > 0
    phase = inner/abs(inner)
    z = left+(phase*right-left)*weight[...,None,None]
    return ball.entropy(z), choices, np.angle(phase)


def experiment(nodes, m, ball, noise=0, pattern="constant"):
    # The same sign sequence is attached by row index in each design.
    signs = np.array([1 if s=="+" else -1 for s in "+--+----+-+++++-++---+++-+"])
    readings = synthesize(nodes)
    def data(t,x):
        if pattern=="constant":
            modulation = 1.
        elif pattern=="smooth":
            modulation = np.cos(2*t+x @ np.array([1.,2.,-3.]))[...,None]
        elif pattern=="oscillatory":
            modulation = np.cos(pi*(t+x.sum(axis=-1))*m/(2*HALF))[...,None]
        else:
            raise ValueError(pattern)
        return readings(t,x)+noise*modulation*signs
    a, choices, phase = reconstruct(data,nodes,m,ball)
    assert choices == [2,1] and abs(phase) > 3
    return a


def constant_sensitivity(ball):
    """First-order gain for one offset per velocity shared by all events."""
    # The noiseless fitted matrices agree. Differentiate the common decoder
    # in 25 product coordinates, then compose with each linear inverse.
    nodes = spread_nodes()
    read = synthesize(nodes)
    def score(data,nodes,offset):
        est,choices,phase = reconstruct(lambda t,x: data(t,x)+offset,nodes,24,ball)
        assert choices == [2,1] and abs(phase) > 3
        return est
    def derivative(data,nodes,direction,h):
        return (score(data,nodes,h*direction)-score(data,nodes,-h*direction))/(2*h)
    rows = np.array([design(u) for u in nodes],float)[:,1:]
    gradient = np.array([derivative(read,nodes,v,1e-5) for v in rows.T])
    for name,nodes,expected,positive in (("octant",sample_nodes(),405.77905,416.25331),
                                         ("spread",spread_nodes(),7.3681284,7.3681781)):
        read = synthesize(nodes)
        weights = gradient @ inverse(tuple(nodes))
        signs = np.sign(weights)
        gain = np.abs(weights).sum()
        central = derivative(read,nodes,signs,1e-6)
        assert abs(gain-expected) < 1e-6*expected
        assert abs(central-gain) < 1e-6*gain
        base = score(read,nodes,0)
        changes = [(score(read,nodes,h*signs)-base)/h for h in (1e-4,-1e-4)]
        assert abs(changes[0]-positive) < 1e-6*positive
        print(f"  {name:6s} constant gain {gain:.9g}, sign check {central:.9g}, "
              f"finite at +/-1e-4: {changes[0]:.9g}, {changes[1]:.9g}")
    return signs


def finite_experiment(ball, signs, base):
    """Errors relative to the same grid with exact leading readings."""
    nodes = spread_nodes()
    deficits = finite_oracle(nodes)
    # Signed changes in millionths. For each sign the two-radius decoder
    # uses opposite absolute errors on the inner and outer deficits.
    # Columns: clean (one, two), + (one, two), - (one, two).
    expected = (
        (-3878.94593,1114.26693, 7911.36981,16896.98224,-15666.72024,-14663.89563),
        (-955.15657,69.63630,-218.33719,1055.90130,-1691.96603,-916.61093),
        (-237.85963,4.35225,-191.80878,65.99321,-283.91044,-57.28864),
        (-59.40653,.27202,-56.52835,4.12457,-62.28470,-3.58054))
    for rho,row in zip((.2,.1,.05,.025),expected,strict=True):
        sigma = rho**10
        def decoder(t,x,two,sign):
            error = sign*sigma*signs
            near = (deficits(t,x,rho)+error)/rho**6
            if not two:
                return near
            far = (deficits(t,x,2*rho)-error)/(2*rho)**6
            return (4*near-far)/3
        def measure(two,sign):
            def data(t,x):
                return decoder(t,x,two,sign)
            a,choices,phase = reconstruct(data,nodes,24,ball)
            assert choices == [2,1] and abs(phase) > 3
            return 1e6*(a-base)
        signed = np.array([[measure(two,sign) for two in (False,True)]
                           for sign in (0,1,-1)])
        assert np.allclose(signed.ravel(),row,rtol=2e-8,atol=2e-5)
        worst = np.max(abs(signed[1:]),axis=0)
        print(f"  rho={rho:g}, sigma={sigma:.6g}, change from leading data in 1e-6 "
              "(one, two, one max over signs, two max over signs):",
              *[f"{a:.8g}" for a in (*abs(signed[0]),*worst)])



def patch_checks():
    """Check that the chart and the real singular gap stay away from zero."""
    intervals = 40
    line = np.linspace(-HALF,HALF,intervals+1)
    y = np.stack(np.meshgrid(line,line,line,indexing="ij"),axis=-1)
    for center, w, pivot in zip(CENTERS,(2,1),(3,4)):
        v = NORMALS[w]
        O = boost(v)
        gamma = 1.25
        spatial = np.eye(3)+gamma**2/(gamma+1)*np.outer(v,v)
        t, x = gamma*(y @ v), y @ spatial+center
        # Strict center choices ensure that the local derivative uses one branch.
        scores = []
        for u in NORMALS:
            z0 = boost(u) @ wave(0.,center) @ boost(u).T
            scores.append(np.linalg.eigvalsh((z0.conj().T @ z0).real)[0])
            if np.array_equal(u,v):
                diagonal = abs(z0[COMP[0],COMP[1]])**2
                assert diagonal[pivot]-max(np.delete(diagonal,pivot)) > .75
        assert scores[w]-max(np.delete(scores,w)) > .08
        z = O @ wave(t,x) @ O.T
        gram = (z.conj().swapaxes(-2,-1) @ z).real
        minimum = np.sqrt(np.linalg.eigvalsh(gram)[...,0]).min()
        maximum_s = np.abs(t-x[...,2]).max()
        slopes = abs(LINEAR)+np.array([0,0,2*QUAD*maximum_s])
        strength = np.linalg.norm(O @ WAVES @ O.T,axis=(-2,-1))
        norm1 = np.abs(gamma*v-spatial.T).sum(axis=1)
        # Uniform bound on the change in Frobenius norm from nearest node.
        variation = np.sum(strength*slopes*norm1)*HALF/intervals
        assert minimum-variation > .1
        assert abs(z[...,COMP[0][pivot],COMP[1][pivot]]).min()-variation > 2
        # The graph over each supported half-ball has its past/future
        # domain inside the selected cube. The largest displacement is 2.
        assert HALF > 2


def run():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    patch_checks()
    circular_checks()
    # A constant gradient should be integrated exactly, with zero mean.
    axis = np.linspace(-1,1,9)
    grid = np.stack(np.meshgrid(axis,axis,axis,indexing="ij"),axis=-1)
    g = np.array([-.8,.1,.4])
    assert np.max(abs(phase_projection(0*grid+g,.25)-grid @ g)) < 1e-12
    ball = Ball(32,36,72,12)
    target = exact_target()
    assert abs(target-44630491/1237500) < 1e-13
    assert abs(ball.entropy(wave(0.,ball.x))-target) < 1e-11
    # Compare independent forward and inverse maps on three noncentral events.
    for nodes in (sample_nodes(),spread_nodes()):
        x = np.array([[.2,-.4,.6],[.5,.1,-.3],[-.2,.3,.7]])
        v = wave(.3,x)[:,COMP[0],COMP[1]]
        actual = fit(synthesize(nodes)(.3,x),inverse(tuple(nodes)))
        assert np.max(abs(actual-v[...,None]*v[:,None,:].conj())) < 1e-9
    print(f"Reference entropy {target:.12f}. The chosen boosts are y, then x.")
    clean = {}
    for m, expected in ((16,-.0010231204),(24,.0001323740),
                        (32,.0000364489),(48,.0000137087)):
        clean[m] = experiment(spread_nodes(),m,ball)
        error = clean[m]-target
        assert abs(error-expected) < 1e-9
        print(f"  {2*(m+1)**3:6d} events, absolute error {abs(error):.7g}")
    fine = Ball(48,54,108,16)
    for m in (24,48):
        change = abs(experiment(spread_nodes(),m,fine)-clean[m])
        assert change < (3e-7 if m==24 else 5e-8)
        print(f"  m={m}, quadrature and cutoff refinement changes estimate by {change:.3g}")
    del fine
    for name,nodes,published in (
            ("octant",sample_nodes(),(62.9401,20.1924,.056868)),
            ("spread",spread_nodes(),(.648209,.116966,.000328185))):
        base = experiment(nodes,24,ball)
        assert abs(base-clean[24]) < 1e-9
        for pattern,value in zip(("constant","smooth","oscillatory"),published):
            changes = [abs(experiment(nodes,24,ball,e,pattern)-base)/e
                       for e in (1e-5,1e-4,1e-3)]
            assert abs(changes[1]-value) < 2e-5*value
            assert max(changes)/min(changes) < 1.1
            print(f"  {name:6s} {pattern:11s}, change per unit noise at 1e-5, 1e-4, 1e-3:",
                  *[f"{a:.7g}" for a in changes])

    signs = constant_sensitivity(ball)
    finite_experiment(ball,signs,clean[24])


if __name__ == "__main__":
    run()
