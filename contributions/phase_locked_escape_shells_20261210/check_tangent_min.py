"""Exact dyadic complex disk branch-and-bound for the escape tangent.

For each tested positive depth n, prove |P_n(c)|=4 implies
|J_n(c)|>(n+1)^2. Integer arithmetic only. See NOTE.md III.H.
Default n=3..10. An exhausted cap is failure, not a certificate.
"""
from math import isqrt
import argparse
import time

S=1<<48

def upper_norm(a,b):
    q=a*a+b*b
    k=isqrt(q)
    return k+(k*k<q)

def lower_norm(a,b):
    return isqrt(a*a+b*b)

def ceildiv(a,b):
    return (a+b-1)//b

def excluded(x,y,h,n,threshold):
    # Parameter square with coordinate halfwidth h/S, contained
    # in disk radius 2h/S; all relevant c satisfy |c|<3.
    r=2*h
    if lower_norm(x,y)-r>=3*S:
        return True,0
    a,b=x,y
    e=r
    j,k=S,0
    f=0
    for i in range(n+1):
        low=lower_norm(a,b)-e
        hi=upper_norm(a,b)+e
        if low>4*S:
            return True,1
        if i==n:
            if hi<4*S:
                return True,2
            if lower_norm(j,k)-f>threshold*S:
                return True,3
            return False,4
        # An oversized enclosure must be subdivided; never exclude it.
        if max(abs(a),abs(b),e)>100000*S or max(abs(j),abs(k),f)>(1<<100)*S:
            return False,5
        pa=upper_norm(a,b)
        ja=upper_norm(j,k)
        en=ceildiv(2*pa*e+e*e,S)+r+2
        fn=ceildiv(2*(pa*f+ja*e+e*f),S)+2
        # Each coordinate rounding error <1/S; Euclidean <2/S.
        j,k=(2*(a*j-b*k))//S+S,(2*(a*k+b*j))//S
        a,b=(a*a-b*b)//S+x,(2*a*b)//S+y
        e,f=en,fn
    raise RuntimeError("unreachable")

def verify(n,threshold,max_boxes=10_000_000):
    # Conjugation symmetry. Closed squares cover [-4,4] x [0,4].
    stack=[(-2*S,2*S,2*S),(2*S,2*S,2*S)]
    count=0
    reasons=[0]*6
    min_h=2*S
    while stack:
        x,y,h=stack.pop()
        count+=1
        ok,reason=excluded(x,y,h,n,threshold)
        if ok:
            reasons[reason]+=1
            min_h=min(min_h,h)
            continue
        if h==1 or count>=max_boxes:
            return False,count,reasons,min_h,(x,y,h,reason)
        half=h//2
        stack.extend((x+dx*half,y+dy*half,half)
                     for dx in [-1,1] for dy in [-1,1])
    return True,count,reasons,min_h,None

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start",type=int,default=3)
    parser.add_argument("--stop",type=int,default=10)
    parser.add_argument("--max-boxes",type=int,default=10_000_000)
    args=parser.parse_args()
    assert 1<=args.start<=args.stop
    total=0
    for n in range(args.start,args.stop+1):
        start=time.time()
        result=verify(n,(n+1)**2,args.max_boxes)
        print(n,result,"seconds",round(time.time()-start,3),flush=True)
        assert result[0],("UNRESOLVED",n,result[-1])
        total+=result[1]
    print(f"PASS: exact complete square exclusions, {total} boxes, depths {args.start}..{args.stop}.")
    print("Finite result only; no all-depth derivative growth theorem.")
