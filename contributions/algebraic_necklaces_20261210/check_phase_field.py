"""Exact finite regressions of the Frobenius clock, not the all-level proof."""
from math import gcd, lcm
from collections import Counter
from functools import lru_cache
import sympy as S

x = S.symbols('x')

@lru_cache(None)
def cycle_census(n):
    t = S.Poly(0, x, modulus=2)
    X = S.Poly(x, x, modulus=2)
    for _ in range(n):
        t = t*t + X
    assert t.degree() == 2**(n-1)
    assert t.diff() == S.Poly(1, x, modulus=2)
    _, factors = t.factor_list()
    assert all(e == 1 for _,e in factors)
    c=Counter(f.degree() for f,_ in factors)
    assert sum(k*v for k,v in c.items()) == 2**(n-1)
    assert all(n % k == 0 for k in c)
    return c

def powered(c, f):
    out=Counter()
    for k,v in c.items():
        g=gcd(k,f)
        out[k//g]+=v*g
    return out

def consecutive_feasible(n,f):
    a,b=powered(cycle_census(n+1),f),powered(cycle_census(n),f)
    if any(k!=1 for k in b): return False
    if any(k>2 for k in a): return False
    return a[1]%2==0 and a[1]//2+a[2]==b[1]

if __name__=='__main__':
    checked=0
    for n in range(3,10):
        L=lcm(n,n+1)
        assert lcm(*cycle_census(n))==n
        assert lcm(*cycle_census(n+1))==n+1
        minimum=n*(n+1)//gcd(2,n+1)
        for f in range(1,L+1):
            assert consecutive_feasible(n,f)==(f%minimum==0),(n,f)
            checked+=1
        print(f'n={n}: minimum={minimum}; full clock={L}; source cycles={dict(cycle_census(n+1))}')
    print('PHASE_FIELD_PASS',checked,'exact powered-Frobenius cases')
