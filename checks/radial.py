"""Radial area and entropy identities.

Bilinear monomial tests (not a proof of localization): use powers r^i,r^j
for the metric potentials A and B. Reconstruct the TT tensor, compute
its integrated gradient by the Cartesian product rule, then include
both surface terms. Compare to the scalar and vector area formulas.
A second test keeps the filling boundary term before setting K_rr(R)=0.
"""
from fractions import Fraction as Q


def check_radial(n, ell, R, i, j):
    L = ell * (ell + n - 1)
    P = L - n
    M = Q((n - 1) * L * P, n)

    def e(k):  # radial Laplacian of r^k, coefficient at r^(k-2)
        return (k - ell) * (k + ell + n - 1)

    def N(t):  # integral of N(r) r^(t-2) dr
        return Q(R**t, (t - 1) * (t + 1))

    def J(t):  # integral of r^t dr / R
        return Q(R**t, t + 1)

    def scalar(i, j):  # angular TT inner products, powers suppressed
        x, y = i + n - 1, j + n - 1
        return (Q(n + 1, n) + Q(2*x*y, L)
                + (x*x - Q(L, n)) * (y*y - Q(L, n)) / M)

    def vector(i, j):
        return 2 + Q(2 * (i+n) * (j+n), P)

    def gradient(inner, shift):  # Cartesian product rule, no rim yet
        k = i + j - 2*shift
        coeff = (k*(k+n-1)*inner(i, j)
                 - e(i)*inner(i-2, j) - e(j)*inner(i, j-2))
        return coeff * N(n+k) / 2

    # Intrinsic terms including the coordinate subtraction and spatial rim
    t = n + i + j - 4
    x, y = i + n - 1, j + n - 1
    surface = 1 + Q(2*x*y, L) - Q((x+1)*(y+1), P)
    lhs = gradient(scalar, 2) - R**t * surface
    rhs = ((i-2)*(j-2) + L) * N(t) + (n-1)*J(t)
    assert M * lhs == e(i) * e(j) * rhs
    lhs = gradient(vector, 1) - 2 * R**(t+2)
    assert P * lhs == 2 * e(i) * e(j) * N(t+2)

    # Extrinsic terms including the unconstrained scalar boundary value
    q = (i - ell) * (j - ell)
    boundary = (ell + n - 1 + Q(L, n)) * R**(t+2)
    lhs = M * scalar(i, j) * N(t+2)
    assert lhs == e(i)*e(j)*N(t+2) + (n-1)*(q*J(t+2) + boundary)
    u = n + i + j
    assert P*vector(i, j)*N(u)/2 == (i*j + L)*N(u) + n*J(u)

    # Radial squares of the displacement and the velocity primitive
    assert (i*j + L)*N(u) == q*N(u) + ell*J(u)
    w = (i + ell + n + 1) * (j + ell + n + 1)
    assert (w - q) * N(u+2) == (2*ell + n + 1) * J(u+2)
