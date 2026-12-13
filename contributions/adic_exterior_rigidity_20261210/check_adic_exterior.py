#!/usr/bin/env python3
"""Independent exact integer audit; not an all-degree proof."""
from fractions import Fraction

def jet(r, limit):
    # r[0]=1 and r*J=t*r', so the coefficients follow triangularly.
    j = [0] * (limit + 1)
    for k in range(1, limit + 1):
        j[k] = (k*r[k] if k < len(r) else 0) - sum(
            r[i]*j[k-i] for i in range(1, min(k, len(r)-1)+1))
    return j

def step(r, gap):
    s = [0] * (2*len(r)-1)
    for i, a in enumerate(r):
        for j, b in enumerate(r):
            s[i+j] += a*b
    s.extend([0]*max(0, gap+1-len(s)))
    s[gap] += 1
    return s

def norm2(q):
    if not q:
        return Fraction(0)
    a, b = abs(q.numerator), q.denominator
    v = 0
    while a % 2 == 0:
        a //= 2
        v -= 1
    while b % 2 == 0:
        b //= 2
        v += 1
    return Fraction(2)**v

def main():
    limit = 1023
    r = [1]
    prev = jet(r, limit)
    peaks = []
    for n in range(1, 11):
        k = 2**n - 1
        r = step(r, k)
        j = jet(r, limit)
        assert all(j[i] == 2*prev[i] for i in range(k))
        assert j[k] - 2*prev[k] == k
        assert j[k] % 2 == 1
        assert norm2(Fraction(j[k], 2**n)) == 2**n
        peaks.append(k)
        prev = j
    coefficients = [Fraction(a, 2**10) for a in prev]
    assert coefficients[0] == 0
    for k in range(1, limit+1):
        n = (k+1).bit_length()-1
        assert norm2(coefficients[k]) <= 2**n <= k+1
    for r in (Fraction(1,2), Fraction(3,4), Fraction(9,10), Fraction(99,100)):
        all_max = max(norm2(a)*r**k for k,a in enumerate(coefficients))
        peak_max = max(norm2(coefficients[k])*r**k for k in peaks)
        assert all_max == peak_max
    print("ADIC_EXTERIOR_EXACT_AUDIT_PASS: 10 stages, 1023 coefficients, four finite weighted envelopes")

if __name__ == "__main__":
    main()
