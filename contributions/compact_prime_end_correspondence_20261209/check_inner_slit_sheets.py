#!/usr/bin/env python3
"""Exact six-root bounds for the actual inner f^6 inverse sheets.

The interval identities are rational. Analytic branch continuation, native
puzzle identification, Koebe estimates and collar construction are proved
in NOTE.md, not inferred from sampled complex points.
"""
from fractions import Fraction as F
from math import prod

A = (F(17865, 10000), F(17866, 10000))
S = 100000
# Each row bounds six successive positive roots, scaled by 10^5.
ROWS = [
    (F(-1, 8), F(1, 8), [(128899,138261),(175370,178023),(7918,18139),(136589,140286),(177549,178591),(2428,10541)]),
    (F(-1, 10), F(-1, 20), [(129865,131781),(175645,176194),(15671,17364),(139399,140009),(178339,178514),(3687,5666)]),
    (F(-1, 20), F(0), [(131776,133664),(176189,176727),(13867,15720),(138750,139421),(178157,178349),(5486,7093)]),
    (F(0), F(1, 20), [(133660,135522),(176722,177252),(11823,13922),(138011,138774),(177949,178167),(6949,8433)]),
    (F(1, 20), F(1, 10), [(135517,137354),(177247,177768),(9391,11887),(137128,138039),(177701,177961),(8300,9793)]),
]

def plus(I, J):
    return I[0]+J[0], I[1]+J[1]

def minus(I, J):
    return I[0]-J[1], I[1]-J[0]

def checked_roots(Y, row):
    out=[]
    previous=Y
    for i,(l,u) in enumerate(row):
        rad = minus(A, previous) if i%3 == 2 else plus(A, previous)
        b=(F(l,S),F(u,S))
        assert 0 < b[0] <= b[1]
        assert b[0]**2 <= rad[0] <= rad[1] <= b[1]**2, (i,rad,b)
        out.append(b)
        previous=b
    return out

def square(I):
    lo,hi=I
    return (F(0) if lo<=0<=hi else min(lo*lo,hi*hi),max(lo*lo,hi*hi))

def main():
    # Source parameter bracket and a common first-six enclosure, re-derived.
    tip=(F(-607918036626757496169199575185708826140,2**128),
         F(-607918036626757496169199575185708826139,2**128))
    C=(-A[1],-A[0])
    assert C[0] < tip[0] < tip[1] < C[1]
    X=[(F(0),F(0))]
    rounded=[('-1.7866','-1.7865'),('1.404982','1.405440'),
             ('.187374','.188762'),('-1.751491','-1.750868'),
             ('1.278938','1.281221'),('-.150918','-.144972')]
    for l,u in rounded:
        lo,hi=plus(square(X[-1]),C)
        b=(F(l),F(u))
        assert b[0] <= lo <= hi <= b[1]
        X.append(b)
    all_roots=[]
    for lo,hi,row in ROWS:
        all_roots.append(checked_roots((lo,hi),row))
    r=all_roots[0]
    assert r[2][0]>0 and r[2][1]<X[3][0]
    assert r[5][0]>0 and r[5][1]<F(1,8)
    assert r[2][1]<F(1,4)
    assert ROWS[1][0]==-F(1,10) and ROWS[-1][1]==F(1,10)
    assert all(ROWS[i][1]==ROWS[i+1][0] for i in range(1,len(ROWS)-1))
    floors=[64*prod(b[0] for b in r) for r in all_roots[1:]]
    assert min(floors)>=F(25,12)
    # Actual inner phase-disk enclosure at the old certified tip radius.
    D=list(map(F,['.0007','.00251','.0071','.00274','.00962','.025']))
    assert F(27,1024)**2<=D[0]
    for j in range(1,6):
        M=max(abs(t) for t in X[j])
        assert 2*M*D[j-1]+D[j-1]**2<=D[j]
    assert X[6][1]+D[5]==-F(29993,250000)<0
    assert X[3][0]-D[2]>F(1,10)
    assert X[6][1]<-F(1,10)
    assert F(2)**20*F(12,25)**19<1
    print('PASS: 30 exact nested-root enclosures; all four derivative slabs; six complex phase radii; strict inner-phase sign; dimension comparison.')
    print('First sheet real image:',all_roots[0][2])
    print('Sixth-step absolute real image:',all_roots[0][5])
    print('Minimum derivative denominator lower bound:',min(floors))
    print('Uniform real-anchor contraction:',F(12,25))
    print('Inner sixth-phase real-part upper bound:',X[6][1]+D[5])

if __name__=='__main__':
    main()
