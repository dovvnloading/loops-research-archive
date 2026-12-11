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
if __name__=="__main__":
    main()
