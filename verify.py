#!/usr/bin/env python3
"""Replay the numerical and exact checks in Appendix F with the standard library."""
from fractions import Fraction as Q
from itertools import product

from checks.radial import check_radial
from checks.observers import check_matched, check_observer, check_frames
from checks.reconstruction import (check_velocities, check_finite_ball, check_next_terms,
                                   check_sharp_count, check_spherical)
from checks.profiles import check_profiles
from checks.null import check_null, check_null_area
from checks.dimensions import check_higher_dimensions
from checks.detector import check_orbit, detector


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    count = 0
    for n, ell, R in product((2,3,4,5,6,9,10,19,23), (2,3,4,9,13),
                             (Q(1), Q(2), Q(2,3))):
        for i, j in product(range(ell, ell+10, 2), repeat=2):
            check_radial(n, ell, R, i, j)
            count += 1
    for D in range(4, 65):
        check_matched(D)
        check_observer(D)
    for D in (4,5,6):
        check_frames(D)
    check_velocities()
    check_sharp_count()
    check_finite_ball()
    check_next_terms()
    check_spherical()
    check_profiles()
    check_higher_dimensions()
    check_null()
    check_null_area()
    check_orbit()
    print("Direct Lorentz transformations passed in D=4,5,6")
    print(count, "power pairs passed six radial identities each")
    print("Quadrupoles, optimal error, observer formulas (D=4..64) and orbit passed")
    detector()


if __name__ == "__main__":
    main()
