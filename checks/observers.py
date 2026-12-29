"""Fixed-frame extrema, directional averages and explicit Lorentz transformations."""
from fractions import Fraction as Q
from itertools import product
from math import sqrt


def check_matched(D):
    # Units Omega_(d-1) A_0^2 R^(d+3)/(G_D hbar)
    d = D-1
    kappa = Q(1, 96*d*(d+2)*(d+4))
    if D == 4:
        assert 6*8*kappa == 8*6*kappa == 48*kappa
        a, b = Q(1), Q(4,3)
        assert 2/(a+b) == Q(6,7) and (b-a)/(a+b) == Q(1,7)
        return
    a, b = Q(4,D+2), Q(2*D,D+2)
    assert 2/(a+b) == 1 and (b-a)/(a+b) == Q(D-2,D+2)
    # Independent angular norms of z, metric gradient and velocity.
    tensor = Q(8, d*(d+2)*32)
    vector = Q(2, d*(d+2)*4*D)
    deficit_T = Q(1, 2*d*(d+2)*(d+4))
    deficit_V = Q(4, 8*d*(d+2)*(d+4))
    assert deficit_T == deficit_V == 48*kappa
    ST = Q(d+3, 2*(d+4))*tensor
    SV = Q(d+3, 2*(d+4))*vector
    assert deficit_T/ST == a and deficit_V/SV == b
    assert ST/SV == Q(D,2)
    assert deficit_T+Q(D,2)*deficit_V == 2*ST


def check_observer(D):
    # Apply the hyperbolic Laplacian to coefficients of I,J,X.
    def lap(u):
        a,b,c = u
        return (2*b, 2*D*b+6*c, 4*(D+2)*c)

    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))

    cD = Q(4*(3*D+2),D)
    area = (1,8,cD)
    entropy = (Q(D+2,4),Q((D+2)**2,D),Q((D+2)**2,D-1))
    first = lap(area)
    second = tuple(a-2*D*b for a,b in zip(lap(first),first))
    channels = [(1,0,0),(-4,1,0),(Q(4*(D-2),D-3),-2,1)]
    weights = [dot(area,u) for u in channels]
    assert weights == [1,4,Q(12*(D-2),D*(D-3))]
    rows = [[dot(row,u)/w for u,w in zip(channels,weights)]
            for row in (first,second,entropy)]
    g,k,r = rows
    k = [z/cD for z in k]
    assert g == [16,4*D+2+Q(12,D),Q(4*(D-1)*(D+3),3)]
    assert k == [12,6*D,Q(2*D*D*(D-1),3)]
    assert r == [Q(D+2,4),Q(D+2,2*D),Q(D+2,2*(D-1))]
    if D == 4:  # no W channel
        for i in [1,2]:
            assert g[i] == 28*r[i]
            assert cD*k[i]/120 == Q(56,15)*r[i]
        return
    det = (g[1]-g[0])*(k[2]-k[0])-(g[2]-g[0])*(k[1]-k[0])
    assert det == Q(4*(D-2)*(D-3)*(2*D+3)*(D*D-4*D-6),3*D) != 0
    assert g[0] < g[1] < g[2] and k[0] < k[1] < k[2]
    assert r[1] < r[2] < r[0]
    # Indistinguishable inputs at a single nonzero speed.
    d = D-1
    for x in (Q(1,100), Q(9,16), Q(4), Q(37)):
        b = [1+x*gi/(2*d)+cD*x*x*ki/(8*d*(d+2))
             for gi,ki in zip(g,k)]
        f = (b[2]-b[1])/(b[2]-b[0])
        assert 0 < f < 1 and f*b[0]+(1-f)*b[2] == b[1]
        assert f*r[0]+(1-f)*r[2] > r[1]


def check_frames(D):
    # Independent Lorentz check. Represent C as a symmetric matrix
    # on ordered bivectors. Transform all indices, then take norms.
    d = D-1
    pairs = [(i,j) for i in range(D) for j in range(i+1,D)]
    eye = [[int(i == j) for j in range(d)] for i in range(d)]
    axes = [(1/(d*(d+2)), [s*b for b in e])
            for e in eye for s in (-1,1)]
    cube = [(d/((d+2)*2**d), [a/sqrt(d) for a in v])
            for v in product((-1,1), repeat=d)]

    def curvature(t,h,e):
        C = {}
        def entry(i,j,k,l,v):
            if v:
                a,b = pairs.index((i,j)),pairs.index((k,l))
                C[a,b] = C[b,a] = v
        if t:
            entry(1,2,3,4,-2*t)
            entry(1,3,2,4,-t)
            entry(1,4,2,3,t)
        entry(0,1,2,3,h)
        entry(0,2,1,3,-h)
        entry(0,3,1,2,-2*h)
        # Diagonal electric component and its pure-trace spatial part
        E = [0,e,-e]+[0]*(d-2)
        for i,j in pairs:
            entry(i,j,i,j,E[j] if i == 0 else (E[i]+E[j])/(d-2))
        return C

    def boosted(C,v,s):
        c = sqrt(1+s*s)
        L = [[c]+[s*b for b in v]] + [
            [s*a]+[x+(c-1)*a*b for x,b in zip(row,v)]
            for a,row in zip(v,eye)]
        B = [[L[i][k]*L[j][l]-L[i][l]*L[j][k]
              for k,l in pairs] for i,j in pairs]
        e = h = r = 0.
        for i,U in enumerate(B):
            for j,V in enumerate(B):
                if i >= d > j:
                    continue
                q = sum(U[a]*V[b]*z for (a,b),z in C.items())**2
                if j < d:
                    e += q
                elif i < d:
                    h += 2*q
                else:
                    r += 4*q
        w = r-4*e/(d-2)
        return w + 4*h + 12*(D-2)*e/(D*(D-3))

    def near(a,b):
        assert abs(a-b) < 1.e-10*max(1.,abs(b)), (a,b)

    for t,h,e in [(int(D > 4),2,0),(0,1,2),(int(D > 4),0,1)]:
        C = curvature(t,h,e)
        W,H,E = 48*t*t,48*h*h,24*(D-2)*e*e/(D*(D-3))
        g = 16*W+(4*D+2+12/D)*H+4*(D-1)*(D+3)*E/3
        k = 12*W+6*D*H+2*D*D*(D-1)*E/3
        for s in (0.25,1.5):
            x = s*s
            value = sum(p*boosted(C,v,s) for p,v in axes+cube)
            target = W+H+E+x*g/(2*d)+(3*D+2)*x*x*k/(2*D*d*(d+2))
            near(value,target)
            if e == 0:
                near(boosted(C,eye[2],s), W*(1+2*x)+H)
