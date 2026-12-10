#!/usr/bin/env python3
"""Independent finite referee checks: companion traces and labelled carry-free assignments."""
from collections import defaultdict
from fractions import Fraction
from math import factorial, prod


def digits(k, p):
    out=[]
    while k:
        k,r=divmod(k,p)
        out.append(r)
    return out


def power(p, n):
    assert n > 0
    v=0
    while n%p==0:
        n//=p; v+=1
    return v


def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def critical(d,m):
    P=[0,1]
    for _ in range(m):
        Q=[1]
        for _ in range(d): Q=poly_mul(Q,P)
        Q[1]+=1; P=Q
    return P


def companion_traces(P):
    D=len(P)-1
    assert P[-1]==1
    # C is multiplication by z on Q[z]/(P), in the monomial basis.
    # Column j of C^k is the remainder z^(j+k) mod P.
    def shift(v):
        top=v[-1]
        return [-top*P[0]]+[v[i-1]-top*P[i] for i in range(1,D)]
    cols=[[int(i==j) for i in range(D)] for j in range(D)]
    for k in range(1,D):
        cols=[shift(col) for col in cols]
        yield k, sum(cols[i][i] for i in range(D))


def check_traces(p,e,m):
    d=p**e; P=critical(d,m); D=d**m
    for k,trace in companion_traces(P):
        a=-Fraction(trace,D)
        if k%(d-1):
            assert a==0, (p,e,m,k,a)
        else:
            w=sum(digits(k,p))//(p-1)
            assert a.denominator==p**w
            assert (a.numerator-(-1)**(w+1)*prod(factorial(x) for x in digits(k,p)))%p==0
    return D-1


def check_assignments(p,e,H):
    # Count actual labelled assignments, rather than root-of-unity filtering,
    # to test the most delicate counting step of PRIME_POWER_LAW.
    d=p**e; L=d-1; D=p**H; a=p**(H%e)
    assert L>1
    checked=0
    for j in range(p*a,p*D+1,L):
        ds=digits(j,p)
        if sum(ds)<p: continue
        units=[p**l for l,s in enumerate(ds) for _ in range(s)]
        # Sorted occupancy vectors merge symmetric states but retain the
        # number of labelled choices by iterating over every box.
        dp={(0,)*p:1}
        for u in units:
            nxt=defaultdict(int)
            for s,count in dp.items():
                for i in range(p):
                    if s[i]+u<=D:
                        t=list(s); t[i]+=u
                        nxt[tuple(sorted(t))]+=count
            dp=nxt
        N=sum(n for s,n in dp.items() if all(x>=a and (x-a)%L==0 for x in s))
        assert N%p**2==(-p)%p**2, (p,e,H,j,N)
        checked+=1
    return checked


def main():
    count=sum(check_traces(*x) for x in [(2,1,5),(2,2,3),(2,3,2),(3,1,3),(3,2,2),(5,1,2),(7,1,2)])
    print('REFEREE_COMPANION_TRACE_PASS', count, 'exact moments including symmetry zeros')
    count=sum(check_assignments(*x) for x in [(2,2,4),(2,3,5),(2,4,4),(3,1,4),(3,2,3),(3,3,3),(5,1,3),(5,2,2),(7,1,2)])
    print('REFEREE_CYCLIC_ASSIGNMENTS_PASS', count, 'intermediate exponents with exact N modulo p^2')


if __name__=='__main__': main()
