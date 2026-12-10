"""Exact rational regression for the finite matched survival reward theorem."""
from fractions import Fraction as F
from itertools import product
import random


def total(xs):
    return sum(xs, F(0))


def verify(p, q, h, k, w, u, v):
    a = total(x*y for x,y in zip(p,h))
    b = total(x*y for x,y in zip(q,k))
    if a == 0 or b == 0:
        return False
    P = [x*y/a for x,y in zip(p,h)]
    Q = [x*y/b for x,y in zip(q,k)]
    T = [[w[i][j]*min(h[i]/a,k[j]/b) for j in range(len(q))]
         for i in range(len(p))]
    assert total(P) == total(Q) == 1
    assert all(total(row) <= P[i] for i,row in enumerate(T))
    assert all(total(T[i][j] for i in range(len(p))) <= Q[j]
               for j in range(len(q)))
    D = max(u+v)-min(u+v)
    G = total(T[i][j]*(D-abs(u[i]-v[j]))
              for i,j in product(range(len(p)),range(len(q))))
    diff = abs(total(x*y for x,y in zip(P,u)) -
               total(x*y for x,y in zip(Q,v)))
    assert diff+G <= D
    return True


def main():
    rng = random.Random(20261210)
    cases = 0
    for _ in range(2500):
        n,m = rng.randrange(1,7),rng.randrange(1,7)
        w = [[F(rng.randrange(0,8),17) for j in range(m)] for i in range(n)]
        p = [total(row)+F(rng.randrange(0,6),13) for row in w]
        q = [total(w[i][j] for i in range(n))+F(rng.randrange(0,6),11)
             for j in range(m)]
        h = [F(rng.randrange(0,8),7) for i in range(n)]
        k = [F(rng.randrange(0,8),7) for j in range(m)]
        u = [F(rng.randrange(-9,10),7) for i in range(n)]
        v = [F(rng.randrange(-9,10),7) for j in range(m)]
        cases += verify(p,q,h,k,w,u,v)
    for n in range(1,101):
        t = F(1,2**n)
        p,q = [F(1,2),F(1,2),F(0)],[F(1,2),F(0),F(1,2)]
        assert total(map(min,p,q)) == F(1,2)
        P,Q = [t/(1+t),1/(1+t),F(0)],[t/(1+t),F(0),1/(1+t)]
        assert total(map(min,P,Q)) == t/(1+t) < t
        w = [[F(1,2),F(0),F(0)],[F(0)]*3,[F(0)]*3]
        assert verify(p,q,[t,F(1),F(1)],[t,F(1),F(1)],w,
                      [F(0),F(1),F(0)],[F(0),F(0),F(0)])
    assert cases > 2000
    print(f"Matched survival reward: {cases} exact rational cases; 100 rare-port controls")


if __name__ == "__main__":
    main()
