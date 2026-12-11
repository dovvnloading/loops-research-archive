"""Independent finite regression: exact rationals, no floating point."""
from fractions import Fraction as F

def p(n, c):
    z = c
    for _ in range(n):
        z = z*z+c
    return z

def bracket(n, l, r, increasing):
    # Opposite signs prove that at least one root is in each returned interval.
    target = F(4)
    for _ in range(24):
        m = (l+r)/2
        v = p(n,m)
        if (v < target) == increasing:
            l = m
        else:
            r = m
    if increasing:
        assert p(n,l) <= target <= p(n,r)
    else:
        assert p(n,r) <= target <= p(n,l)
    return l,r

def add(a,b):
    return (a[0]+b[0],a[1]+b[1])

def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def sqnorm(a):
    return a[0]**2+a[1]**2

def main():
    for n in range(1,10):
        assert 0 <= p(n,F(1,4)) <= F(1,2)
        assert p(n,F(-2)) == 2
        a, A = bracket(n,F(1,4),F(4),True)
        b, B = bracket(n,F(-4),F(-2),False)
        assert a-B > F(9,4)
        # These are root brackets, not a claim about floating approximations.
    count=0
    for i in range(-12,13):
        for j in range(-12,13):
            c=(F(i,4),F(j,4))
            if sqnorm(c)>16:
                continue
            z=c
            prev=None
            for n in range(8):
                if sqnorm(z)>=16:
                    assert sqnorm(z)<=400
                    if prev is not None:
                        assert sqnorm(prev)<16
                    for k in range(3):
                        assert sqnorm(c)<=sqnorm(z)
                        assert 16*sqnorm(c)<=sqnorm(z)**2
                        w=add(mul(z,z),c)
                        assert sqnorm(w)>=9*sqnorm(z)
                        z=w
                    count+=1
                    break
                prev=z
                z=add(mul(z,z),c)
    assert count>0
    print(f"Verified 9 pairs of separated exact radius-four root brackets and {count} Gaussian-rational first-shell examples (3 subsequent steps each).")
    print("Finite regression only; the universal alias argument is in the note and Lean source.")

def cusp_regression():
    pairs=0
    orbit_checks=0
    budgets=0
    root_errors=0
    for m in range(1,11):
        e=F(1,16*m*m)
        for c in (F(1,4)+e,F(1,4)+F(3,2)*e,F(1,4)+2*e):
            z=c
            for j in range(m+1):
                assert 0<=z<=F(1,2)+3*j*e
                assert z>=c+j*(c-F(1,4))
                orbit_checks+=1
                if j<m:
                    z=z*z+c
            assert z<=1
            for k in range(4):
                assert 2*max(1,z)<=2**(2**k)
                if k<3:
                    z=z*z+c
            pairs+=1
    for k in range(513):
        m=4*k+32
        e=F(1,16*m*m)
        penalty=(4+128*4**k)*F(1,2**m)
        assert penalty<e/2
        budgets+=1
    for j in range(1,100):
        b=F(1,2**j)
        for i in range(1,17):
            q=1+b*F(i,16)
            for h in range(17):
                r=1+(q-1)*F(h,16)
                assert 0<=q-r*r/q<=2*b
                assert 0<=1-r/q<=b
                root_errors+=1
    print(f"PASS: {pairs} exact real-orbit cases; {orbit_checks} bottleneck steps; {budgets} dyadic budgets; {root_errors} rational fill-error cases.")
    print("Finite regression only; the all-depth derivations and analytic assumptions are in NOTE.md.")

if __name__=="__main__":
    main()
    cusp_regression()
