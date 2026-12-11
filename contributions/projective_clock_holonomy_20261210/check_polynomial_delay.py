#!/usr/bin/env python3
"""Independent finite-field coefficient regression; not a proof over C."""
from itertools import product
from math import comb

def trim(xs,p):
    xs=[x%p for x in xs]
    while len(xs)>1 and xs[-1]==0: xs.pop()
    return tuple(xs)

def square(q,p):
    out=[0]*(2*len(q)-1)
    for i,a in enumerate(q):
        for j,b in enumerate(q): out[i+j]+=a*b
    return trim(out,p)

def translate(q,c,p):
    out=[0]*len(q)
    for i,a in enumerate(q):
        for j in range(i+1): out[j]+=a*comb(i,j)*pow(-c,i-j,p)
    return trim(out,p)

def advance(q,c,d,p):
    s=list(square(q,p)); s[0]=(s[0]+d)%p
    if any(s[1::2]): return None
    return translate(s[::2],c,p)

def charts(m,p):
    # Exhaust all charts at small degree; beyond that use the necessary
    # parity filter: even square forces a polynomial to be even or odd.
    if m<=3:
        for lo in product(range(p),repeat=m):
            for lead in range(1,p): yield lo+(lead,)
        return
    inds=list(range(m%2,m,2))
    for lo in product(range(p),repeat=len(inds)):
        for lead in range(1,p):
            a=[0]*(m+1); a[m]=lead
            for i,v in zip(inds,lo): a[i]=v
            yield tuple(a)

def lift(chain,c,d,p):
    q=chain[0]; first=[0]*(2*len(q)-1)
    for i,a in enumerate(q):
        for j in range(i+1): first[2*j]+=a*comb(i,j)*pow(c,i-j,p)
    out=[trim(first,p)]
    for q in chain:
        s=list(square(q,p)); s[0]+=d
        out.append(trim(s,p))
    return out

def run(p,maxdeg):
    assert p>maxdeg
    scans=transitions=aliases=0
    max_clock={}
    for m in range(1,maxdeg+1):
        population=list(charts(m,p))
        for c,d in product(range(p),repeat=2):
            for q in population:
                scans+=1; x=q
                for L in range(1,7):
                    x=advance(x,c,d,p)
                    if x is None: break
                    transitions+=1
                    assert len(x)-1==m
                    if c!=d and L>=2:
                        aliases+=1
                        assert m%(2**(L-2))==0,(p,m,c,d,L,q)
                        max_clock[m]=max(max_clock.get(m,0),L)
    constructions=0
    for c,d in product(range(1,p),repeat=2):
        if c==d: continue
        s=d*pow(c,-1,p)%p
        rr=[r for r in range(1,p) if r*r%p==s]
        if not rr: continue
        chain=[(0,rr[0]),(0,s),((d-s*s*c)%p,s*s%p)]
        for k in range(5):
            assert len(chain)-1==k+2
            assert all(len(q)-1==2**k for q in chain)
            for j in range(len(chain)-1):
                assert advance(chain[j],c,d,p)==chain[j+1]
            constructions+=1
            chain=lift(chain,c,d,p)
    print(f'F_{p}: {scans} initial chart/parameter triples, {transitions} exact transitions, {aliases} unequal prefixes of length >=2, {constructions} sharp constructions; maximum unequal clock by degree {max_clock}')
    return scans,transitions,aliases,constructions

if __name__=='__main__':
    a=run(5,4); b=run(7,6)
    print('TOTAL',tuple(x+y for x,y in zip(a,b)))
    print('PASS: finite-field regression only; complex theorem requires the proof.')
