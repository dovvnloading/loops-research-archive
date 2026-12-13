#!/usr/bin/env python3
"""Exact arithmetic for the real slit-domain decoration certificate.

The written proof supplies the native ray cuts, holomorphic branches,
Koebe/Schwarz--Pick interpretation, and induction for all critical times.
This checker uses rational arithmetic only. It verifies the finite
inequalities used there, uniformly on the stated real parameter interval.
"""
from fractions import Fraction as F


def interval_step(x, c):
    l, u = x
    lo = 0 if l <= 0 <= u else min(l*l, u*u)
    return lo+c[0], max(l*l, u*u)+c[1]


def enclose(x, l, u):
    assert F(l) <= x[0] <= x[1] <= F(u), (x,l,u)


def sqrt_bounds(x, l, u):
    l, u = F(l), F(u)
    assert 0 <= l <= u and l*l <= x[0] <= x[1] <= u*u
    return l,u


def branch_abs(y, a, inner, outer):
    r = sqrt_bounds((a[0]+y[0],a[1]+y[1]),*inner)
    return sqrt_bounds((a[0]-r[1],a[1]-r[0]),*outer)


def main():
    a=(F('1.7865'),F('1.7866'))
    c=(-a[1],-a[0])
    # The certified algebraic tip bracket lies strictly inside the family.
    tip=(F(-607918036626757496169199575185708826140,2**128),
         F(-607918036626757496169199575185708826139,2**128))
    assert c[0] < tip[0] < tip[1] < c[1]
    # Round outward at each step using explicit decimal rational intervals.
    expected=[('-1.7866','-1.7865'),('1.404982','1.405440'),
              ('.187374','.188762'),('-1.751491','-1.750868'),
              ('1.278938','1.281221'),('-.150918','-.144972')]
    x=(F(0),F(0))
    for l,u in expected:
        enclose(interval_step(x,c),l,u)
        x=(F(l),F(u))
    x2=tuple(map(F,expected[1])); x3=tuple(map(F,expected[2])); x6=tuple(map(F,expected[5]))
    assert F('-0.2') < x6[0] <= x6[1] < 0 < x3[0] <= x3[1] < F('.2')
    assert -x6[0] < x3[0]
    # For every point of [-1/5,1/5], phases 1 and 2 have strict signs
    # and lie in the two exterior real bands. Monotonicity in x^2 then
    # proves f^3([x6,x3]) is contained in [x6,x3].
    p=interval_step((F(-1,5),F(1,5)),c)
    q=interval_step(p,c)
    assert p[1]<F('-1.7') and q[0]>F('1.2')
    # Negative ray itinerary barrier: x0 <= -1.15, |y0| <= .15.
    # Assuming x0,x1,x2,x3 < 0 forces the following contradictory bounds.
    T,eps,A=F('1.15'),F('.15'),F('1.35')
    assert A < a[0] and x2[0]>A
    assert a[1]+eps**2 < A**2
    X1,Y1,Y2,X2=F('.487'),F('.405'),F('.395'),F('1.549')
    assert T**2-eps**2-a[1] >= -X1
    assert 2*A*eps <= Y1 and 2*X1*Y1 <= Y2
    assert X1**2-a[0] <= -X2
    assert X2**2-Y2**2-a[1] > 0
    assert A-T>=eps
    # Selected inverse branches on the slit plane U preserve U;
    # their depth-two real sections avoid all actual critical values.
    p=branch_abs((-A,A),a,('.660','1.772'),('.12','1.07'))
    assert p[1]<A
    left=branch_abs((-p[1],-p[0]),a,('.846','1.292'),('.70','.98'))
    right=branch_abs(p,a,('1.380','1.691'),('.30','.64'))
    for lo,hi in (left,right):
        assert F('.2')<lo<=hi<F('1.2')
    # Root disk gap: |z| <= 1/5. f^2(z) lies in a forbidden strip;
    # |f^3(z)| < 1 implies G(z) <= log(3)/8 < H=log(4/3).
    rad=F(1,5)
    error=2*a[1]*rad**2+rad**4
    assert error<eps and x2[0]-error>T
    assert x3[1]+2*x2[1]*error+error**2<1
    E=F(4,3)
    assert 3<E**8
    # Common chart J_A(w)=2 A w/(1+w^2).
    # P/A has norm < 3 and slit clearance at least 1/9.
    B=F(3); clearance=eps/A
    assert (1+a[1])*E<A*B
    assert clearance==F(1,9)
    s=1-clearance/(8*B**2)
    assert s==F(647,648)
    zeta_gap=F(1,16)
    assert 2*A*zeta_gap/(1-zeta_gap**2)<rad
    tau=zeta_gap/2
    R=((1+s)/(1-s))**4
    eta=(tau/R)**2
    lam=2*s/(1+s*s)
    rho=(1-s*s)/(8*s*R)
    assert tau==F(1,32) and eta==F(1,8099498027377293888400000000)
    assert lam==F(838512,838513) and rho==F(1,7284144939624000)
    assert 0<lam<1 and 0<eta<1 and 0<rho
    print('PASS: exact real interval, ray barrier, depth-two critical-value clearance, root gap, chart and contraction constants.')
    print('c interval:',c,'; s:',s,'; tau:',tau,'; lambda:',lam,'; eta:',eta,'; rho:',rho)


if __name__ == '__main__':
    main()
