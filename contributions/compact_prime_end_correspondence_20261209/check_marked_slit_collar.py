#!/usr/bin/env python3
"""Exact constants for a full period-three marked-carrier collar.

All calculations are rational. The geometric realization, Rouche and Koebe
arguments are in NOTE.md; this script does not certify those analytic inputs.
"""
from fractions import Fraction as F


def main():
    amin, amax = F('1.7865'), F('1.7866')
    x2l, x2u, x3u = F('1.404982'), F('1.405440'), F('.188762')
    # These enclosures are independently derived by check_real_slit_collar.py
    # and by the kernel-checked RealDecorationSlitCertificate.first_six.
    assert x2l <= amin**2-amax and amax**2-amin <= x2u
    assert x2u**2-amin <= x3u
    R = F(1, 4)
    D = 2*amax*R**2+R**4
    lead = 4*amin*x2l*R**2
    error = 2*x2u*R**4+D**2
    margin = lead-x3u-error-R
    assert margin > F('0.126')
    # Both entire outer phase disks are outside the thickened slit domain.
    slit_x, slit_y = F('1.17'), F('.23')
    assert -amin+R**2 < -slit_x and R**2 < slit_y
    assert x2l-D > slit_x and D < slit_y
    # Stronger negative itinerary barrier.
    x0, y0, x0abs = F('1.15'), F('.24'), F('1.36')
    x1abs, y1abs, y2abs, x2abs = map(F, ('.522','.653','.682','1.514'))
    assert amax+y0**2 < x0abs**2
    assert x0**2-y0**2-amax >= -x1abs
    assert 2*x0abs*y0 <= y1abs and 2*x1abs*y1abs <= y2abs
    assert x1abs**2-amin <= -x2abs
    barrier_margin = x2abs**2-y2abs**2-amax
    assert barrier_margin == F('.040472') > 0
    delta = F(1,100)
    assert slit_x-x0 >= delta and y0-slit_y >= delta
    # Bounded common root target W is in the original slit plane U.
    A=F(27,20)
    E=F(4,3)
    assert slit_x < A and (1+amax)*E < 4 < 5
    # Negative fixed point is between -.94 and -.92.
    p=lambda t,a:t*t-t-a
    assert p(F('-.94'),amax)>0 and p(F('-.92'),amin)<0
    # Real anchor contraction: t=sqrt(a+y), |y|<=.94;
    # t in [l,u], and t^2(a-t) is bounded below by the smaller
    # endpoint of the concave cubic t^2(amin-t).
    l,u=F('.92'),F('1.652')
    assert l*l <= amin-F('.94') and amax+F('.94') <= u*u
    assert u < amin and 2*amin-6*l < 0
    lower=min(l*l*(amin-l),u*u*(amin-u))
    assert lower > F(9,25)
    contraction=F(5,12)
    assert 4*F(3,5)*contraction==1
    # Explicit distortion/collar ratio from the prior root chart.
    s=F(647,648)
    B=4*A*s/(1-s)**2
    Rs=((1+s)/(1-s))**4
    rho=delta/(4*Rs*B)
    assert rho>0 and B==F(11319912,5)
    # Dimension <= log(2)/log(12/5) < 4/5 without a logarithm test.
    assert 2**5*contraction**4 < 1
    print('PASS: period-three Rouche, phase bands, wider ray barrier, real anchor contraction and collar constants.')
    for name,value in [('Rouche margin',margin),('phase2 radius',D),('barrier margin',barrier_margin),('product square floor',lower),('rate',contraction),('B',B),('relative collar rho',rho)]:
        print(f'{name} = {value}')


if __name__=='__main__':
    main()
