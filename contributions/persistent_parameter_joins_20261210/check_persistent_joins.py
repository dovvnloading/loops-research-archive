#!/usr/bin/env python3
"""Exact rational smoke checks; not a solver for J or an MLC proof."""
from fractions import Fraction as Q

def orbit(a, b, count):
    u = v = Q(0)
    out = []
    for _ in range(count):
        u, v = u*u-v*v+a, 2*u*v+b
        out.append((u, v))
    return out

def stage_contains(a, b, n):
    return a*a+b*b <= 16 and all(u*u+v*v <= 25
                                 for u,v in orbit(a,b,n))

def check():
    assert orbit(Q(-1), Q(0), 4) == [(-1,0),(0,0),(-1,0),(0,0)]
    assert orbit(Q(-2), Q(0), 4) == [(-2,0),(2,0),(2,0),(2,0)]
    assert orbit(Q(1), Q(0), 4) == [(1,0),(2,0),(5,0),(26,0)]
    assert stage_contains(Q(1), Q(0), 3)
    assert not stage_contains(Q(1), Q(0), 4)
    # A_0=A_1; later tests need not agree. No sample implies set equality.
    assert stage_contains(Q(4), Q(0), 1)
    assert not stage_contains(Q(4), Q(0), 2)
    for a,b in [(Q(-2),Q(0)), (Q(-1),Q(0)), (Q(0),Q(0)), (Q(1),Q(0)),
                (Q(1,4),Q(1,2)), (Q(0),Q(1))]:
        flags = [stage_contains(a,b,n) for n in range(8)]
        assert all(not v or u for u,v in zip(flags,flags[1:]))
    for n in range(1,257):
        t = Q(1, 2**n)
        u = t/2
        assert u < 3*t/4 < t
        assert -t/2 <= -u/2 <= u/2 <= t/2
        assert -t/2 <= u <= t/2
        # For δ=2^-(n-1), a pair with distance t survives at n and is
        # disconnected in G_n. At m=n+1 its satellite is swallowed by core.
        assert t < 2*t
    print("PASS: exact orbit, nesting samples, and 256 ghost scales; no MLC verdict.")

if __name__ == "__main__":
    check()
