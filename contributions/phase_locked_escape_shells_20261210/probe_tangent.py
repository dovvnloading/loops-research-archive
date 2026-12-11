"""Floating-point diagnostics, NOT a certificate of sheet or global minimum."""
import argparse
from fractions import Fraction
import numpy as np

def p_j(c,n):
    p=c.copy()
    j=np.ones_like(c)
    for _ in range(n):
        j=2*p*j+1
        p=p*p+c
    return p,j

def transport(c,raw,n,steps=24):
    target=4*raw
    start=16*raw+c
    for k in range(1,steps+1):
        tar=start+(target-start)*(k/steps)
        for _ in range(8):
            p,j=p_j(c,n)
            delta=(p-tar)/j
            c=c-delta
            if np.max(np.abs(delta))<2e-14:
                break
    p,j=p_j(c,n)
    return c,j,np.abs(p-target)

def full_circle(N):
    K=32*2**N
    turns=(np.arange(K)+.5)/K
    u=np.exp(2j*np.pi*turns)
    c=4*u
    raw=u.copy()
    for n in range(1,N+1):
        old=c.copy()
        raw=raw*raw
        c,j,res=transport(c,raw,n)
        a=1/np.abs(j)
        k=np.argmax(a)
        print("full",n,"sample_min_J",1/a[k],"ratio",1/a[k]/(n+1)**2,
              "phase",turns[k],"max_move",np.max(np.abs(c-old)),
              "residual",np.max(res),flush=True)

def targeted(N,qs,offsets):
    # Use exact modular rational anchors to avoid repeated angular
    # phase amplification at very high n. Offsets are scaled by 2^-N.
    base=np.repeat(np.array([float(q) for q in qs]),len(offsets))
    off=np.tile(offsets,len(qs))
    c=4*np.exp(2j*np.pi*(base+np.ldexp(off,-N)))
    for n in range(1,N+1):
        rat=np.repeat(np.array([(q.numerator*pow(2,n,q.denominator))%q.denominator/q.denominator
                                for q in qs]),len(offsets))
        raw=np.exp(2j*np.pi*(rat+np.ldexp(off,n-N)))
        c,j,res=transport(c,raw,n,16)
    J=np.abs(j).reshape(len(qs),len(offsets))
    errors=res.reshape(len(qs),len(offsets))
    for q,values,err in zip(qs,J,errors):
        k=np.argmin(values)
        print("target",N,float(q),"sample_min_J",values[k],"ratio",
              values[k]/(N+1)**2,"offset",offsets[k],"residual",np.max(err),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",type=int,default=12)
    parser.add_argument("--target",type=int,nargs="*",default=[12,24,48,64,96,128])
    args=parser.parse_args()
    if args.full>0:
        full_circle(args.full)
    bits="".join(str(i.bit_count()%2) for i in range(256))
    thue=Fraction(int(bits,2),2**256)
    qs=[Fraction(0),Fraction(1,3),Fraction(1,7),Fraction(2,7),
        Fraction(1,15),Fraction(1,5),Fraction(1,31),thue]
    for n in args.target:
        targeted(n,qs,np.linspace(-4,4,257))
    print("DIAGNOSTIC ONLY: finite floating-point continuation, no uniform derivative claim.")
