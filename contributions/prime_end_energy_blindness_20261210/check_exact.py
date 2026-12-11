from fractions import Fraction as Q

def check(n):
    a,r=Q(1,n),1-Q(1,2**n)
    N=4*2**n
    d,power=a,r
    b=[]
    for j in range(1,N+1):
        assert 0<=d and j*d<=a
        b.append(d*power)
        d*=(j-a)/Q(j+1)
        power*=r
    mass=sum(b)
    tail=a*power/((N+1)*(1-r))
    assert mass<=Q(1,2)<=mass+tail
    E=sum(k*x*x for k,x in enumerate(b))
    assert E<=a*mass<=Q(1,2*n)
    blocks=0
    k=1
    while k<len(b):
        hi=min(2*k,len(b))
        m=sum(b[k:hi])
        e=sum(i*b[i]*b[i] for i in range(k,hi))
        h=sum(Q(1,i) for i in range(k,hi))
        assert h<=1 and m*m<=e*h<=e
        blocks+=1
        k*=2
    assert 1-r==Q(1,2)**n
    return N,blocks

if __name__=="__main__":
    terms=blocks=0
    for n in range(2,8):
        N,B=check(n)
        terms+=N
        blocks+=B
    print(f"Verified {terms} rational coefficients, {blocks} dyadic bands; exact mass enclosure and energy upper bounds.")
