"""Directed-integer certificates for real positive radius-four contour roots.

This verifies finite brackets and derivative enclosures, not an asymptotic
constant or a complex global minimum. All endpoints and comparisons are exact.
"""
from fractions import Fraction as F

S = 1 << 160

def ceildiv(a, b):
    return -((-a) // b)

def eval_interval(n, cl, ch, classify=False):
    assert 0 <= cl <= ch
    lo, hi = cl, ch
    jl = jh = S
    for k in range(n+1):
        if classify and lo > 4*S:
            return 1, k
        if k == n:
            if classify:
                return (-1 if hi < 4*S else 1 if lo > 4*S else 0), k
            return (lo, hi, jl, jh)
        # If a bound has become excessively wide, fail closed rather than
        # exponentiating an enormous integer. No uncertain box is excluded.
        assert hi <= 8*S or not classify, ('uncertain large iterate', n, k)
        if not classify:
            assert hi <= 8*S, ('root bracket too wide', n, k)
        jl, jh = (2*lo*jl)//S+S, ceildiv(2*hi*jh,S)+S
        lo, hi = lo*lo//S+cl, ceildiv(hi*hi,S)+ch
    raise AssertionError('unreachable')

def root_bracket(n):
    a, b = S//4, S//2
    assert eval_interval(n,a,a,True)[0] == -1
    assert eval_interval(n,b,b,True)[0] == 1
    for _ in range(130):
        m = (a+b)//2
        if m == a:
            break
        sign, _ = eval_interval(n,m,m,True)
        if sign < 0:
            a = m
        elif sign > 0:
            b = m
        else:
            break
    assert eval_interval(n,a,a,True)[0] == -1
    assert eval_interval(n,b,b,True)[0] == 1
    lo, hi, jl, jh = eval_interval(n,a,b)
    assert lo <= 4*S <= hi
    assert a>S//4
    assert jh-jl < max(1,jl//10**8)
    return a,b,jl,jh

def decimal_out(lo, hi, places=8):
    unit=10**places
    a=(lo.numerator*unit)//lo.denominator
    b=ceildiv(hi.numerator*unit,hi.denominator)
    return f'[{a//unit}.{a%unit:0{places}d}, {b//unit}.{b%unit:0{places}d}]'

def check_gauges():
    gauge_checks=clip_checks=0
    for i in range(1,129):
        s=F(i,64)
        for j in range(-128,129):
            x=F(j,32)
            y=x+x*x+s*s
            g=lambda t:t/(s+abs(t))
            assert g(y)-g(x)>=s/14
            gauge_checks+=1
    for i in range(1,65):
        s=F(i,512)
        for j in range(-128,1025):
            x=F(j,512)
            y=x+x*x+s*s
            clip=lambda t:max(-s,min(s,t))
            d=clip(y)-clip(x)
            assert 0<=d<=5*s*s
            assert (y-x)*d<=25*s**4
            clip_checks+=1
    return gauge_checks,clip_checks

def main():
    gc,cc=check_gauges()
    print(f'PASS: {gc} exact saturated-clock steps, {cc} exact clipped-clock steps.')
    for n in (16,32,64,128,224,256,512,1024,2048,4096):
        a,b,jl,jh=root_bracket(n)
        gaplo,gaphi=F(a-S//4,S)*n*n,F(b-S//4,S)*n*n
        tanglo,tanghi=F(jl,S*n**3),F(jh,S*n**3)
        if n>=224:
            assert F(4,25)<=gaplo<=gaphi<=784
            assert F(1,3000000)<=tanglo<=tanghi<=200
        print(f'n={n:4d}: n^2(c-1/4)={decimal_out(gaplo,gaphi)}; J/n^3={decimal_out(tanglo,tanghi)}')
    print('PASS: ten certified positive-axis contour brackets; no complex global minimum or limit inferred.')

if __name__=='__main__':
    main()
