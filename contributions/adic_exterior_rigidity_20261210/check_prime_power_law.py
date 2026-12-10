#!/usr/bin/env python3
"""Exact modular checks of prime-power degree and the non-prime-power boundary."""
from math import factorial, prod
from fractions import Fraction

def digits(k, p):
    a = []
    while k:
        a.append(k % p)
        k //= p
    return a

def valuation(x, p):
    if not x:
        raise AssertionError('zero residue cannot certify a valuation')
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

def mul(a, b, mod):
    out = [0] * (len(a) + len(b) - 1)
    aa = [(i, x) for i, x in enumerate(a) if x]
    bb = [(j, y) for j, y in enumerate(b) if y]
    for i, x in aa:
        for j, y in bb:
            out[i+j] += x*y
    return [x % mod for x in out]

def orbit(d, m, mod):
    a = [0, 1]
    for _ in range(m):
        b = [1]
        for _ in range(d):
            b = mul(b, a, mod)
        b[1] = (b[1]+1) % mod
        a = b
    return a

def audit(p, e, m):
    d = p**e
    mod = p**(e*m+2)
    a = orbit(d, m, mod)
    n = len(a)-1
    countp = 0
    for k in range(1,n+1):
        if (k-1) % (d-1):
            assert a[k] == 0
            continue
        ds = digits(k,p)
        v = (sum(ds)-1)//(p-1)
        assert valuation(a[k],p) == v
        assert ((a[k]//p**v)*prod(factorial(x) for x in ds)-(-1)**v) % p == 0
        countp += 1
    r = a[::-1]
    J = [0]*n
    countj = 0
    for k in range(1,n):
        J[k] = (k*r[k] - sum(r[i]*J[k-i] for i in range(1,k))) % mod
        if k % (d-1):
            assert J[k] == 0
            continue
        ds = digits(k,p)
        w = sum(ds)//(p-1)
        v = e*m-w
        assert valuation(J[k],p) == v
        assert (J[k]//p**v-(-1)**(w+1)*prod(factorial(x) for x in ds)) % p == 0
        countj += 1
    print(f'PRIME_POWER_DIGIT_LAW_PASS p={p} e={e} d={d} m={m}: {countp} forward coefficients, {countj} jets, exact units and symmetry zeros')

if __name__ == '__main__':
    for p,e,m in [(2,1,10),(2,2,5),(2,3,3),(2,4,2),(3,1,6),(3,2,3),(3,3,2),(5,1,4),(5,2,2),(7,1,3)]:
        audit(p,e,m)
    for d,p in [(6,2),(6,3),(10,2),(10,5)]:
        k=d-1
        expected=Fraction(sum(digits(k,p)),p-1)
        actual=valuation(d,p)
        assert actual != expected
        print(f'COMPOSITE_COUNTEREXAMPLE d={d}, p={p}, k={k}: exponent {actual}, naive digit exponent {expected}')
