#!/usr/bin/env python3
from collections import defaultdict

def digits(n,p):
    out=[]
    while n:
        n,r=divmod(n,p)
        out.append(r)
    return out

def pin_count(p,e,H):
    d=p**e; L=d-1; D=p**H; a=p**(H%e)
    total=0
    for j in range(p*a,D,L):
        ds=digits(j,p)
        if sum(ds)<p: continue
        units=[p**l for l,b in enumerate(ds) for _ in range(b)]
        for u in sorted(set(units)):
            remain=units.copy(); remain.remove(u)
            target=((a-u)%L,)+(a,)*(p-1)
            E=sum(target)
            assert E>0 and (j-u-E)%L==0
            assert (target[0]//p**(H%e))%p==0
            dp={(0,)*p:1}
            for v in remain:
                nxt=defaultdict(int)
                for state,ct in dp.items():
                    for k in range(p):
                        ss=list(state); ss[k]=(ss[k]+v)%L
                        nxt[tuple(ss)]=(nxt[tuple(ss)]+ct)%p
                dp=nxt
            assert dp.get(target,0)==p-1,(p,e,H,j,u,target,E)
            total+=1
    return total

if __name__=='__main__':
    cases=[(2,2,6),(2,3,7),(2,4,5),(3,1,5),(3,2,4),(3,3,3),(5,1,3),(5,2,2),(7,1,2)]
    print('PINNED_MODULAR_ASSIGNMENT_PASS',sum(pin_count(*c) for c in cases),'pinned choices')
