#!/usr/bin/env python3
"""Exact Laurent-polynomial and Gaussian-rational tests of the affine alias.

The quotient z^N=W encodes the entire zero-parameter inverse cloud. On
|z|=R its complex conjugate is R^2/z; no floating point roots are used.
Finite regression only, independent of the Lean inverse-tree proof.
"""
from fractions import Fraction as Q
from itertools import product


def add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Q(0)) + v
    return {k: v for k, v in r.items() if v != 0}


def multiply(p, q):
    r = {}
    for i, a in p.items():
        for j, b in q.items():
            r[i+j] = r.get(i+j, Q(0)) + a*b
    return {k: v for k, v in r.items() if v != 0}


def reduce_mod(p, n, w):
    r = {}
    for k, a in p.items():
        d, j = divmod(k, n)
        r[j] = r.get(j, Q(0)) + a*w**d
    return {k: v for k, v in r.items() if v != 0}


def main():
    radii = list(map(Q, (2, 3, 8, 64))) + [Q(5, 4), Q(17, 16)]
    aliases = 0
    moments = 0
    contrasts = 0
    for R, depth in product(radii, range(1, 9)):
        N = 2**depth
        W = R**N
        # J(z) is the exact restriction of L_R to this root circle.
        J = {1: Q(1), -1: Q(1)}
        p = J
        for _ in range(depth):
            p = add(multiply(p, p), {0: Q(-2)})
        assert p == {N: Q(1), -N: Q(1)}
        assert reduce_mod(p, N, W) == {0: W + 1/W}
        # L_R is injective: its real singular values are positive.
        assert 1-1/R**2 > 0
        assert (1+1/R**2)/(1-1/R**2) == (R**2+1)/(R**2-1)
        aliases += 1
        if depth >= 3:
            powers = {0: Q(1)}
            for k in range(1, 7):
                powers = multiply(powers, J)
                if k in (2, 4, 6):
                    # The constant coefficient of the quotient equals the
                    # exact empirical mean over z^N=W (roots of unity).
                    assert reduce_mod(powers, N, W).get(0, 0) == {2: 2, 4: 6, 6: 20}[k]
                    moments += 1
    for R, S in product(radii, repeat=2):
        if R == S:
            continue
        # A common chart L(z)=a*z+b*conj(z) with the second harmonic moment
        # of the -2 cloud at R needs ab=1/R^2. At S it needs ab=1/S^2.
        ab = 1/R**2
        residual = abs(2*ab*S**2-2)
        assert residual > 0
        assert abs(ab)*abs(S**2-R**2) == residual/2
        for ab in (Q(0), Q(1, 7), Q(-3, 5), Q(2), 1/R**2, 1/S**2):
            e = max(abs(2*ab*R**2-2), abs(2*ab*S**2-2))
            assert abs(ab)*abs(S**2-R**2) <= e
            contrasts += 1
    print(f"PASS: {aliases} exact all-depth Laurent aliases, {moments} harmonic moment cases, {contrasts} radial-contrast bounds")
    print("Finite regression only; the general argument is in the Lean declarations and NOTE.md.")


if __name__ == '__main__':
    main()
