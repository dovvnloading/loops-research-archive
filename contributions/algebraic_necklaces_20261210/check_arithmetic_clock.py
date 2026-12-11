"""Exact finite regression of the all-pairs resultant law; not its proof."""
from math import gcd
import sympy as S


def v2(x):
    assert x
    x = abs(int(x))
    return (x & -x).bit_length() - 1


def counts(t):
    return sum(int(S.mobius(t//a))*2**(a-1) for a in S.divisors(t))


def predicted(n, m, s):
    return sum(counts(t)*((min(n,m)//t)*(s+t)+s-1)
               for t in S.divisors(gcd(n,m)))


def main():
    x = S.symbols('x')
    P = [S.Poly(0, x, domain=S.ZZ)]
    for k in range(1, 8):
        P.append(P[-1]**2 + S.Poly(x, x, domain=S.ZZ))
    checked = 0
    for R in [4,8,12,16,20,24,32,48]:
        s = v2(R)
        for n in range(1, 7):
            for m in range(n+1, 8):
                v = v2(S.resultant(P[n]-R, P[m]-R))
                want = predicted(n,m,s)
                assert v == want, (R,n,m,v,want)
                checked += 1
    print('ALL_PAIRS_RESULTANT_PASS', checked, 'exact integer resultants; max degree', P[-1].degree())
    exceptional = 0
    for R in [-14,-10,-6,-2,2,6,10,14,18,22,34,66]:
        for n in range(1,7):
            for m in range(n+1,8):
                res = S.resultant(P[n]-R,P[m]-R)
                if R == 2 and n >= 2:
                    assert res == 0
                else:
                    want = predicted(n,m,1)
                    if n >= 2:
                        want += v2(R-2)-1
                    assert v2(res) == want, (R,n,m,v2(res),want)
                exceptional += 1
    print('CHEBYSHEV_CORRECTION_PASS', exceptional, 'exact resultants including common-root cases')
    for s in range(2,17):
        R = 2**s
        for n in range(1,257):
            e = (s+1)*n+s-1
            mod = 2**(e+1)
            c = (R-R*R)%mod
            z = 0
            for _ in range(n):
                z = (z*z+c)%mod
            assert (z-R)%mod == 2**e
    print('ADJACENT_CLOCK_PASS', 15*256, 'exact modular checks')


if __name__ == '__main__':
    main()
