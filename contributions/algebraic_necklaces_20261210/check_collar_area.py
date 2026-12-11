"""Exact rational enclosure of the disjoint parameter collars.

No floating-point number participates in the classifications or bounds.
Default run is a finite regression; --tolerance enables adaptive refinement.
"""
from fractions import Fraction as Q
from argparse import ArgumentParser

ZERO = Q(0)
LOW = Q(9)
HIGH = Q(256, 9)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def mul(a, b):
    v = [x*y for x in a for y in b]
    return min(v), max(v)


def sq(a):
    x, y = a
    return (ZERO if x <= 0 <= y else min(x*x,y*y), max(x*x,y*y))


def classify(x, y, n):
    """-1 outside, 1 inside, 0 undecided (closed boxes)."""
    u, v = x, y
    for j in range(1, n+1):
        lo, hi = add(sq(u), sq(v))
        # At any positive time a critical value above 16/3 escapes
        # monotonically, by the actual quadratic escape inequality.
        if lo > HIGH:
            return -1
        if j == n:
            if hi < LOW:
                return -1
            return 1 if LOW <= lo and hi <= HIGH else 0
        uv = mul(u,v)
        u, v = add(sub(sq(u),sq(v)),x), add(add(uv,uv),y)
    raise AssertionError('positive n required')


def halves(a):
    m = (a[0]+a[1])/2
    return (a[0],m),(m,a[1])


def bounds(n, depth):
    assert n >= 1 and depth >= 0
    root = (Q(-6),Q(6))
    stack = [(root,root,0)]
    lo = hi = ZERO
    while stack:
        x,y,k = stack.pop()
        area = (x[1]-x[0])*(y[1]-y[0])
        tag = classify(x,y,n)
        if tag == 1:
            lo += area
            hi += area
        elif tag == 0:
            if k == depth:
                hi += area
            else:
                stack.extend((a,b,k+1) for a in halves(x) for b in halves(y))
    assert ZERO <= lo <= hi <= 144
    return lo,hi


def refine(n, tolerance, depth):
    assert tolerance > 0
    while True:
        lo,hi = bounds(n,depth)
        if hi-lo <= tolerance:
            return depth,lo,hi
        depth += 1


def main():
    p = ArgumentParser()
    p.add_argument('--level',type=int)
    p.add_argument('--depth',type=int,default=6)
    p.add_argument('--tolerance',type=Q)
    args = p.parse_args()
    if args.level is not None:
        if args.tolerance is not None:
            d,lo,hi = refine(args.level,args.tolerance,args.depth)
        else:
            d = args.depth
            lo,hi = bounds(args.level,d)
        print(args.level,d,str(lo),str(hi))
        return
    lowers = []
    for n in range(1,7):
        coarse = bounds(n,9)
        lo,hi = bounds(n,10)
        assert coarse[0] <= lo <= hi <= coarse[1]
        lowers.append(lo)
        # Float conversion is solely for human-readable output.
        print(f'n={n}: exact [{lo}, {hi}] ({float(lo):.6f}, {float(hi):.6f})')
    assert sum(lowers) <= Q(22,7)*HIGH
    # Degenerate point boxes form an independent exact no-revisit check.
    points = 0
    for i in range(-24,25):
        for j in range(-24,25):
            x,y = Q(i,4),Q(j,4)
            tags = [classify((x,x),(y,y),n) for n in range(1,9)]
            assert 0 not in tags and tags.count(1) <= 1
            points += 1
    print(f'PASS: 6 collar bounds, nested refinements, {points} exact points; no uniform area-rate assertion.')

if __name__ == '__main__':
    main()
