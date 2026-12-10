"""Independent exact arithmetic regressions for projective survival relays."""
from fractions import Fraction as F
from itertools import product
from random import Random


def total(xs):
    return sum(xs, F(0))


def main():
    rng = Random(20261210)
    circle = [(F(1-t*t,1+t*t),F(2*t,1+t*t)) for t in map(F,range(-10,11))] + [(F(-1),F(0))]
    assert all(x*x+y*y == 1 for x,y in circle)
    for _ in range(1500):
        r = F(rng.randrange(0,100),100)
        s = (1+r)/(1-r)
        pts = rng.choices(circle,k=rng.randrange(1,15))
        mu = [F(rng.randrange(0,5),2**rng.randrange(0,120)) for _ in pts]
        if not total(mu):
            mu[0] = F(1,2**200)
        f = [F(rng.randrange(0,101),100) for _ in pts]
        K = [(1-r*r)/((x-r)**2+y*y) for x,y in pts]
        assert all(1/s <= k <= s for k in K)
        a,b = total(m*k*v for m,k,v in zip(mu,K,f)),total(m*k for m,k in zip(mu,K))
        c,d = total(m*v for m,v in zip(mu,f)),total(mu)
        assert abs(a/b-c/d) <= r
        P,Q = [m*k/b for m,k in zip(mu,K)],[m/d for m in mu]
        assert total(map(min,P,Q)) >= 1-r
    for j in range(100):
        r = F(j,100); s = (1+r)/(1-r)
        q = [1/(1+s),s/(1+s)]; p = [s*q[0],q[1]/s]
        assert total(p) == total(q) == 1 and p[0]-q[0] == r
    print('Circular gate: 1500 exact rational laws and 100 sharp extremizers')

    for _ in range(1500):
        n,m = rng.randrange(1,7),rng.randrange(1,7)
        W = [[F(rng.randrange(0,8),17) for j in range(m)] for i in range(n)]
        if not total(total(row) for row in W):
            W[0][0] = F(1,17)
        p = [total(row)+F(rng.randrange(0,6),13) for row in W]
        q = [total(W[i][j] for i in range(n))+F(rng.randrange(0,6),11) for j in range(m)]
        s0 = F(rng.randrange(1,8))
        h = [1/s0+(s0-1/s0)*F(rng.randrange(0,11),10) for i in range(n)]
        k = [1/s0+(s0-1/s0)*F(rng.randrange(0,11),10) for j in range(m)]
        A,B = total(x*y for x,y in zip(p,h)),total(x*y for x,y in zip(q,k))
        a,b = [W[i][j]*h[i] for i,j in product(range(n),range(m))],[W[i][j]*k[j] for i,j in product(range(n),range(m))]
        gamma = min(total(a)/A,total(b)/B)
        gain = gamma*2/(1+s0*s0)
        assert total(min(x/A,y/B) for x,y in zip(a,b)) >= gain
        u,v = [F(rng.randrange(0,11),10) for i in range(n)],[F(rng.randrange(0,11),10) for j in range(m)]
        R = min(1-abs(u[i]-v[j]) for i,j in product(range(n),range(m)) if W[i][j])
        P,Q = [x*y/A for x,y in zip(p,h)],[x*y/B for x,y in zip(q,k)]
        assert abs(total(x*y for x,y in zip(P,u))-total(x*y for x,y in zip(Q,v)))+gain*R <= 1
    print('Partial relay: 1500 exact two-carrier projective coverage and reward cases')

    windows = 0
    for _ in range(1000):
        D = [F(rng.randrange(0,100),7)]; E = []; c = []
        for k in range(rng.randrange(1,40)):
            ck = F(rng.randrange(0,11),10); ek = F(rng.randrange(0,11),2**(k+1))
            c.append(ck); E.append(ek)
            D.append(((1-ck)*D[-1]+ek)*F(rng.randrange(0,11),10))
        for m in range(len(D)):
            for n in range(m,len(D)):
                assert D[n] <= total(E[m:n])+D[m]/(1+total(c[m:n]))
                windows += 1
    for _ in range(1500):
        D,delta = F(rng.randrange(0,200),17),F(rng.randrange(0,100),19)
        c = F(rng.randrange(0,101),100)
        E = c*delta*F(rng.randrange(0,101),100)
        Dnext = ((1-c)*D+E)*F(rng.randrange(0,101),100)
        assert max(Dnext-delta,0)+c*max(D-delta,0) <= max(D-delta,0)
    print('Cumulative clock: 1000 histories,',windows,'exact windows, 1500 clipped relative-error cases')


if __name__ == '__main__':
    main()
