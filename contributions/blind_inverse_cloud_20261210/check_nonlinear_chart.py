#!/usr/bin/env python3
"""Independent rational checks of the quantitative nonlinear-chart estimates.

The proof is uniform; these finite cases check arithmetic constants and
adversarial parameters (zero, tiny nonzero, complex reflection). No floats.
"""
from fractions import Fraction as Q
from itertools import product
from check_exact import G, ZERO, ONE, as_g


def l1(z):
    return abs(z.re) + abs(z.im)


def main():
    for seq in [(3, 3, 3, 3), (200000, 500, 23, 6)]:
        for u, v in zip(seq, seq[1:]):
            assert u + 3 <= v*v
    seq = (200000, 400, 19, 4)
    for u, v in zip(seq, seq[1:]):
        assert v*v + 3 <= u
    assert 4**2 - 3**2 == 7
    params = [ZERO, as_g(-2), as_g(-1), as_g(Q(1, 4)), G(Q(0), Q(1)),
              G(Q(-3, 7), Q(2, 5)), G(Q(1, 10000), Q(-1, 9999))]
    scales = [ONE, as_g(Q(1, 2)), G(Q(2), Q(-1)), G(Q(3, 5), Q(4, 5))]
    s, A, C = Q(1, 2), Q(3), Q(3)
    oriented = 0
    for c, d, a, B in product(params, params, scales, (Q(1), Q(2), Q(7))):
        assert s*s <= a.norm_sq() <= A*A
        assert c.norm_sq() <= C*C and d.norm_sq() <= C*C
        h2 = a**2*(-c) - (-d)
        h4 = a**4*(c**2-c) - (d**2-d)
        eta = max(l1(h2)/(2*B), l1(h4)/(4*B**3))
        k = 2*B + 2*B*(A*A+1)*C + 4*B**3
        assert s**8*(c-d).norm_sq() <= (k*eta*(2*A*A+1))**2
        oriented += 1
    # Exact Joukowski alias: same nonlinear map on both circles, common
    # real-linear chart with b = 1/(R*S). Its mean error is constant
    # on each shell and equals |1/R-1/S|. All quantities are rational.
    nonlinear = 0
    radii = list(map(Q, (2, 3, 8, 64))) + [Q(5, 4), Q(17, 16)]
    for R, S in product(radii, repeat=2):
        if R == S:
            continue
        b = 1/(R*S)
        e = max(abs(1/R**2-b)*R, abs(1/S**2-b)*S)
        assert e == abs(1/R-1/S)
        D = abs(R*R-S*S)
        M = max(R, S)
        B = max(M+1/M, (1+b)*M)
        assert abs(b)*D <= 2*B*e
        eta = e+M*2*B*e/D
        A, C, s = Q(1), Q(2), Q(1)
        K = 2*B + 2*B*(A*A+1)*C + 4*B**3
        assert s**4*2 <= K*eta*(2*A*A+1)
        nonlinear += 1
    print(f"PASS: exact reference schedules, {oriented} oriented error cases, {nonlinear} nonlinear two-shell cases")
    print("Finite arithmetic regression only; no physical tower comparison is certified.")


if __name__ == '__main__':
    main()
