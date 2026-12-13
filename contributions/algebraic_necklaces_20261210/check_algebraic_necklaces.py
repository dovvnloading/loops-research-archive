"""Independent exact arithmetic regressions for the algebraic-necklace packet.
This does not test any asymptotic local-connectivity claim or Lean compilation.
"""
from fractions import Fraction as Q


def trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return trim(out, p)


def rem(a, b, p):
    a = a[:]
    inv = pow(b[-1], -1, p)
    while a and len(a) >= len(b):
        q = a[-1] * inv % p
        k = len(a) - len(b)
        for j, x in enumerate(b):
            a[j + k] = (a[j + k] - q * x) % p
        a = trim(a, p)
    return a


def gcd(a, b, p):
    while b:
        a, b = b, rem(a, b, p)
    return a


def polynomial_certificate(n, p):
    d = 2 ** (n - 1)
    P = [0, 1]
    for _ in range(n - 1):
        P = mul(P, P, p)
        P[1] = (P[1] + 1) % p
    assert len(P) == d + 1 and P[-1] == 1
    A = P
    for _ in range(n - 1):
        A = mul(A, A, p)
    A[0] = (A[0] - pow(4, d, p)) % p
    assert len(A) == d*d + 1 and A[-1] == 1
    D = trim([i*A[i] for i in range(1, len(A))], p)
    assert len(D) == d*d
    return len(gcd(A, D, p)) == 1


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mulc(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def sq(a):
    return mulc(a, a)


def norm2(a):
    return a[0]**2 + a[1]**2


def divc(a, b):
    q = norm2(b)
    assert q != 0
    return mulc(a, (b[0]/q, -b[1]/q))


def phase_check(c, z, steps):
    first = z
    correction = (Q(1), Q(0))
    base = z
    for _ in range(steps):
        assert norm2(z) >= 16 and norm2(c) <= norm2(z)
        assert 16*norm2(c) <= norm2(z)**2
        factor = add((Q(1), Q(0)), divc(c, sq(z)))
        correction = mulc(sq(correction), factor)
        base = sq(base)
        next_z = add(sq(z), c)
        assert norm2(next_z) >= 9*norm2(z)
        assert next_z == mulc(base, correction)
        z = next_z
    assert norm2(first) >= 16


def main():
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
    witnesses = []
    for n in range(1, 7):
        p = next((p for p in primes if polynomial_certificate(n, p)), None)
        assert p is not None, n
        witnesses.append((n, 4**(n-1), p))
    print('Exact squarefreeness certificates (n, degree, prime):', witnesses)
    # Monicity and degree-preserving reduction plus gcd=1 prove
    # squarefreeness over Q, hence C, for these six actual integer polynomials.
    checked = 0
    for x in range(-8, 9):
        for y in range(-8, 9):
            c = (Q(x, 4), Q(y, 4))
            z = (Q(0), Q(0))
            for n in range(1, 7):
                z = add(sq(z), c)
                if norm2(z) >= 16:
                    phase_check(c, z, 3)
                    checked += 1
                    break
    assert checked > 0
    print('Exact rational complex phase-product, ratio and growth regressions:', checked, 'escaped parameters, 3 steps each')
    count = 0
    for d in [1, 2, 3, 4, 5, 8, 16, 32, 64, 128, 256]:
        t = Q(1, 4*d)
        assert Q(3,4) <= (1-t)**d
        assert (1+t)**d <= Q(4,3)
        if d <= 64:
            needle = lambda j: min(Q(1), Q(j,d))
            assert needle(0) == 0 and needle(d) == 1
            for j in range(d*d):
                assert abs(needle(j+1)-needle(j)) <= Q(1,d)
                count += 1
    print('Exact collar powers: 11 degrees; adjacent-edge negative control:', count, 'pairs')
    print('All finite exact regressions passed. No claim of uniform tail decay or Lean validation.')


if __name__ == '__main__':
    main()
