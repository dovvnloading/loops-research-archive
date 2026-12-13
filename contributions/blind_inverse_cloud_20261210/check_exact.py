#!/usr/bin/env python3
"""Exact Gaussian-rational regression; independent of the inverse-tree proof.

Newton identities recover root power sums directly from monic iterates,
including critical multiplicities. No numerical roots or floats are used.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


@dataclass(frozen=True)
class G:
    re: Q = Q(0)
    im: Q = Q(0)

    def __add__(self, other):
        other = as_g(other)
        return G(self.re + other.re, self.im + other.im)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-as_g(other))

    def __rsub__(self, other):
        return as_g(other) + (-self)

    def __mul__(self, other):
        other = as_g(other)
        return G(self.re * other.re - self.im * other.im,
                 self.re * other.im + self.im * other.re)

    __rmul__ = __mul__

    def conjugate(self):
        return G(self.re, -self.im)

    def norm_sq(self):
        return self.re ** 2 + self.im ** 2

    def __truediv__(self, other):
        other = as_g(other)
        num = self * other.conjugate()
        return G(num.re / other.norm_sq(), num.im / other.norm_sq())

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        z = G(Q(1))
        for _ in range(n):
            z *= self
        return z


def as_g(x):
    return x if isinstance(x, G) else G(Q(x))


ZERO = G()
ONE = G(Q(1))


def multiply_polys(p, q):
    r = [ZERO] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def inverse_polynomial(c, w, depth):
    p = [ZERO, ONE]
    for _ in range(depth):
        p = multiply_polys(p, p)
        p[0] += c
    p[0] -= w
    assert p[-1] == ONE
    return p


def moment(p, k):
    # Newton identities for the monic polynomial, with repeated roots.
    n = len(p) - 1
    sums = [as_g(n)]
    for j in range(1, k + 1):
        v = sum((p[n - i] * sums[j - i]
                 for i in range(1, min(j - 1, n) + 1)), ZERO)
        if j <= n:
            v += j * p[n - j]
        sums.append(-v)
    return sums[k] / n


def intensity(x, y, z):
    if x == ZERO:
        return Q(0), Q(0)
    return (y / x**2).norm_sq(), (z / x**3).norm_sq()


def main():
    params = [ZERO, as_g(-2), as_g(-1), as_g(Q(1, 4)),
              G(Q(0), Q(1)), G(Q(-3, 7), Q(2, 5)),
              G(Q(1, 10000), Q(-1, 9999))]
    seeds = [ZERO, as_g(1), G(Q(-1, 3), Q(5, 7))]
    scales = [ONE, G(Q(2), Q(-1)), G(Q(1, 7), Q(1, 11))]
    cases = 0
    for c, w, n in product(params, seeds, (3, 4, 5)):
        p = inverse_polynomial(c, w, n)
        m1, m2, m4, m6 = (moment(p, k) for k in (1, 2, 4, 6))
        assert (m1, m2, m4, m6) == (ZERO, -c, c**2-c, 3*c**2-c**3)
        for a in scales:
            x, y, z = a**2*m2, a**4*m4, a**6*m6
            t = x**2-y
            assert t == a**4*c and x**2 == c*t
            if c == ZERO:
                assert x == ZERO and intensity(x, y, z) == (0, 0)
            else:
                assert x**2/t == c
                expected = ((ONE-ONE/c).norm_sq(), (ONE-3*ONE/c).norm_sq())
                assert intensity(x, y, z) == expected
                assert intensity(x.conjugate(), y.conjugate(), z.conjugate()) == expected
            cases += 1
    aliases = 0
    for c, w, a in product(params, seeds, scales):
        d = a**2*c
        wp = a**4*(w-c)+d
        p = inverse_polynomial(c, w, 2)
        pp = inverse_polynomial(d, wp, 2)
        assert [pp[i]*a**i for i in range(5)] == [a**4*x for x in p]
        assert moment(p, 4) == w-c+c**2
        aliases += 1
    # Audit the exact bilinear identity used by the Lipschitz proof, not a
    # floating-point evaluation of the norm inequality itself.
    stability = 0
    for c, d, a, b in product(params, params, scales, scales):
        p, q, t, s = -a**2*c, -b**2*d, a**4*c, b**4*d
        assert (c-d)*t == (p-q)*(p+q)+d*(s-t)
        # Square both sides of the proposed nonnegative bound to keep the
        # Gaussian-rational test exact. e = max of the two norm errors.
        kappa = min(a.norm_sq()**2, b.norm_sq()**2)
        L = max(a.norm_sq(), b.norm_sq())
        e_sq = max((p-q).norm_sq(), (t-s).norm_sq())
        assert kappa**2*(c-d).norm_sq() <= (2*L+1)**2*e_sq
        stability += 1
    print(f"PASS: {cases} exact affine moment cases, {aliases} depth-two polynomial aliases, "
          f"{stability} exact cross-defect stability cases")
    print("Finite regression only; general proofs are in NOTE.md and the Lean module.")


if __name__ == "__main__":
    main()
