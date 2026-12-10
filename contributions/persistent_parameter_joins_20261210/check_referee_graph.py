#!/usr/bin/env python3
"""Referee regression: independent all-pairs rational geometry and graph closure.

This checks the Python reference algorithm, not all graphs or MLC.
"""
from fractions import Fraction as Q
from itertools import product
import json
import random
from check_rational_disk_graph import grid_test, scale


def sqdist(x, y):
    return sum((a-b)**2 for a,b in zip(x,y))


def oracle(coarse, fine, n, m, r, d):
    L, M = scale(n), scale(m)
    P = {v: tuple(Q(a,L) for a in v) for v in coarse}
    F = {v: tuple(Q(a,M) for a in v) for v in fine}
    contacts = {a: {u for u in P if sqdist(P[u],F[a]) <= (Q(2,L)+Q(2,M))**2}
                for a in F}
    local = {a: {u for u in P if sqdist(P[u],F[a]) <= r*r} for a in F}
    # Independent transitive closure by repeated set expansion, not offset BFS.
    reach = {}
    for a, allowed in local.items():
        for u in allowed:
            R = {u}
            while True:
                T = R | {v for v in allowed if any(sqdist(P[v],P[w]) <= Q(4,L)**2 for w in R)}
                if T == R:
                    break
                R = T
            reach[a,u] = R
    bad = {(a,b,u,v) for a,b in product(F, repeat=2)
           if sqdist(F[a],F[b]) < d*d
           for u,v in product(contacts[a],contacts[b])
           if v not in reach.get((a,u), set())}
    return bad


def check_case(coarse, fine, n, m, r, d):
    expected = oracle(coarse, fine, n, m, r, d)
    actual = grid_test(coarse, fine, n, m, r, d)
    assert actual['pass'] == (not expected), (coarse,fine,n,m,r,d,actual,expected)
    if not actual['pass']:
        assert tuple(actual[k] for k in ('a','b','u','v')) in expected
    return actual['pass']


def check():
    rng = random.Random(35220261210)
    # Same endpoint with clipped contacts; exact edge/tolerance tangencies;
    # empty/no-contact families; and opposite signs across two lattice scales.
    cases = [
        ({(0,0),(4,0)}, {(0,0),(4,0)}, 0,0,Q(1),Q(1,4)),
        ({(0,0),(5,0)}, {(0,0),(5,0)}, 0,0,Q(1),Q(5,16)),
        ({(0,0),(5,0)}, {(0,0),(5,0)}, 0,0,Q(1),Q(81,256)),
        ({(0,0),(4,0)}, {(0,0)}, 0,0,Q(1,8),Q(1,16)),
        (set(), {(0,0)}, 0,1,Q(1),Q(1)),
        ({(0,0)}, set(), 0,1,Q(1),Q(1)),
        ({(0,0)}, {(100,100)}, 0,1,Q(1),Q(1)),
        ({(-4,0),(0,0),(4,0)}, {(-34,0),(34,0)}, 0,1,Q(1),Q(1)),
    ]
    grid = list(product(range(-8,9), repeat=2))
    for t in range(500):
        n, m = 0, t % 2
        L, M = scale(n), scale(m)
        coarse = set(rng.sample(grid, rng.randrange(0,13)))
        if t % 5 == 0 and n == m:
            fine = set(coarse)
        else:
            seeds = list(coarse) or [(0,0)]
            fine = set()
            for _ in range(rng.randrange(0,10)):
                u,v = rng.choice(seeds)
                fine.add((u*M//L+rng.randrange(-5,6),v*M//L+rng.randrange(-5,6)))
        r = Q(rng.randrange(1,25),16)
        d = Q(rng.randrange(1,25),32)
        cases.append((coarse,fine,n,m,r,d))
    outcomes = [check_case(*c) for c in cases]
    print(json.dumps({'cases': len(cases), 'passes': sum(outcomes),
                      'failures_with_checked_witness': len(cases)-sum(outcomes),
                      'seed': 35220261210,
                      'scope': 'deterministic independent reference regression, not formal extraction'},sort_keys=True))


if __name__ == '__main__':
    check()
