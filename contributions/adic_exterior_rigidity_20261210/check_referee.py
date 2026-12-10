#!/usr/bin/env python3
"""Quadratic companion trace: independent integer check, not a proof."""
from fractions import Fraction

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def check(m):
    P=[0,1]
    for _ in range(m):
        P=mul(P,P)
        P[1]+=1
    D=len(P)-1
    assert D==2**m and P[-1]==1
    cols=[[int(i==j) for i in range(D)] for j in range(D)]
    def shift(v):
        top=v[-1]
        return [-top*P[0]]+[v[i-1]-top*P[i] for i in range(1,D)]
    for k in range(1,D):
        cols=[shift(col) for col in cols]
        a=-Fraction(sum(cols[i][i] for i in range(D)),D)
        assert a.denominator==2**k.bit_count() and a.numerator%2
    return D-1

if __name__=='__main__':
    print('QUADRATIC_REFEREE_COMPANION_TRACE_PASS',sum(check(m) for m in range(1,7)),'exact moments')
