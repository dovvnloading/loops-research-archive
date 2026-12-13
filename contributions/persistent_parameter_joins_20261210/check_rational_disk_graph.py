#!/usr/bin/env python3
"""Exact rational disk-graph tests. A finite PASS is not an MLC verdict."""
from collections import deque
from fractions import Fraction as Q
import argparse
import json

def scale(n):
    if n < 0:
        raise ValueError("nonnegative clock required")
    return 16 ** (n + 1)

def accepted(p, n):
    """Evaluate the actual critical orbit with integer numerators."""
    i, j = p
    L = scale(n)
    if 4*(i*i+j*j) > 49*L*L:
        return False
    u, v, D = i, j, L
    for k in range(1, n+1):
        if 4*(u*u+v*v) > 81*D*D:
            return False
        if k < n:
            D *= D
            u, v = u*u-v*v+i*(D//L), 2*u*v+j*(D//L)
    return True

def centers(n):
    # The parameter cutoff permits a smaller enumeration than [-5L,5L]^2.
    B = 7*scale(n)//2
    return {(i,j) for i in range(-B,B+1) for j in range(-B,B+1)
            if accepted((i,j),n)}

OFFSETS = [(i,j) for i in range(-4,5) for j in range(-4,5)
           if 0 < i*i+j*j <= 16]

def touching(a, fineL, coarse, coarseL):
    """Closed disk intersection; all tangencies included."""
    i, j = a
    x, y = i*coarseL//fineL, j*coarseL//fineL
    T = 4*(fineL+coarseL)**2
    return {(u,v) for u in range(x-4,x+6) for v in range(y-4,y+6)
            if (u,v) in coarse and
            (u*fineL-i*coarseL)**2+(v*fineL-j*coarseL)**2 <= T}

def in_window(u,a,L,M,r):
    return ((u[0]*M-a[0]*L)**2+(u[1]*M-a[1]*L)**2)*r.denominator**2 <= (
        r.numerator*L*M)**2

def within(a,b,L,d):
    return ((a[0]-b[0])**2+(a[1]-b[1])**2)*d.denominator**2 < (
        d.numerator*L)**2

def reachable(seed, vertices, allowed):
    if not allowed(seed):
        return set()
    seen = {seed}
    queue = deque([seed])
    while queue:
        u,v = queue.popleft()
        for dx,dy in OFFSETS:
            w = (u+dx,v+dy)
            if w in vertices and w not in seen and allowed(w):
                seen.add(w)
                queue.append(w)
    return seen

def nearby(a,fine,L,d):
    B = (d.numerator*L+d.denominator-1)//d.denominator
    if (2*B+1)**2 >= len(fine):
        candidates = fine
    else:
        candidates = ((a[0]+i,a[1]+j) for i in range(-B,B+1)
                      for j in range(-B,B+1))
    return (b for b in candidates if b in fine and within(a,b,L,d))

def grid_test(coarse,fine,n,m,r,d):
    """Return a universal PASS or one exact failed graph demand."""
    r,d = Q(r),Q(d)
    if not (m >= n >= 0 and r > 0 and d > 0):
        raise ValueError("require m>=n>=0 and positive thresholds")
    L,M = scale(n),scale(m)
    # Exact shortcut valid for arbitrary same-stage disk families.
    if n == m and coarse == fine and d <= Q(4,L) and r >= Q(4,L)+d:
        return {"pass":True,"method":"universal three-edge diagonal lemma"}
    # Every center is within 7 of every other center in the actual lattice.
    # If the entire coarse graph is connected and all local windows contain
    # it, all universal demands hold, regardless of endpoint proximity.
    if r >= 7 and coarse and all(4*(i*i+j*j)<=49*L*L for i,j in coarse) and all(
            4*(i*i+j*j)<=49*M*M for i,j in fine):
        if len(reachable(next(iter(coarse)),coarse,lambda _:True)) == len(coarse):
            return {"pass":True,"method":"one connected full carrier"}
    touch = {}
    def contacts(a):
        if a not in touch:
            touch[a] = touching(a,M,coarse,L)
        return touch[a]
    for a in sorted(fine):
        U = contacts(a)
        if not U:
            continue
        u = min(U)
        R = reachable(u,coarse,lambda q: in_window(q,a,L,M,r))
        missing = U-R
        if missing:
            return {"pass":False,"a":a,"b":a,"u":u,"v":min(missing),
                    "method":"same-endpoint separated carrier contact"}
        for b in nearby(a,fine,M,d):
            missing = contacts(b)-R
            if missing:
                return {"pass":False,"a":a,"b":b,"u":u,"v":min(missing),
                        "method":"separated or out-of-window carrier contact"}
    return {"pass":True,"method":"exhaustive local finite graph demands"}

def self_test():
    L=scale(0)
    S=centers(0)
    assert len(S)==sum(1 for i in range(-56,57) for j in range(-56,57)
                       if i*i+j*j<=56**2)
    assert (56,0) in S and (57,0) not in S
    # Integer orbit recurrence and equality with independent Fractions.
    for n in range(1,5):
        L2=scale(n)
        for i,j in [(-2*L2,0),(-L2,0),(0,0),(L2,0),(0,L2),
                    (L2//4,L2//2),(L2//2,L2//2)]:
            a,b=Q(i,L2),Q(j,L2)
            u=v=Q(0)
            ok=a*a+b*b<=Q(49,4)
            for _ in range(n):
                u,v=u*u-v*v+a,2*u*v+b
                ok=ok and u*u+v*v<=Q(81,4)
            assert accepted((i,j),n)==ok
    assert touching((0,0),L,{(4,0),(5,0),(0,0)},L)=={(4,0),(0,0)}
    # Exhaustive actual stage-zero connectivity (not a mere sample).
    global_result=grid_test(S,S,0,0,Q(7),Q(1,2))
    assert global_result["pass"]
    diagonal_result=grid_test(S,S,0,0,Q(1,2),Q(1,8))
    assert diagonal_result["pass"]
    # Synthetic disjoint disks: close centers but no local graph route.
    T={(0,0),(5,0)}
    bad=grid_test(T,T,0,0,Q(1),Q(1,2))
    assert not bad["pass"]
    # Same example can be made to pass merely by shrinking the tolerance.
    assert grid_test(T,T,0,0,Q(1),Q(1,16))["pass"]
    print(json.dumps({"actual_stage_zero_centers":len(S),
        "actual_global_test":global_result,"actual_diagonal_test":diagonal_result,
        "synthetic_bad_witness":bad,"scope":"finite exact checks only"},sort_keys=True))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test",nargs=4,metavar=("N","M","R","DELTA"))
    args=p.parse_args()
    if args.test:
        n,m,r,d=args.test
        n,m=int(n),int(m)
        S=centers(n)
        T=S if m==n else centers(m)
        print(json.dumps({"n":n,"m":m,"carrier_count":len(S),
            "endpoint_count":len(T),"result":grid_test(S,T,n,m,Q(r),Q(d))},
            sort_keys=True))
    else:
        self_test()
