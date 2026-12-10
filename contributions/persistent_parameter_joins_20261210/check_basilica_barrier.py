#!/usr/bin/env python3
"""Independent integer certificate of a continuous finite escape wall.
No sampled-point membership oracle, floating point, or ray landing is used.
"""
from fractions import Fraction as Q
from math import isqrt
import json

S = 2**64
WALL_RE = -3*S//4
A = (-47*S//64, S//8)
B = (-101*S//128, S//8)
WA = (-9115395144915353600, 1159709795175890944)
WB = (-3844890702320238592, -3954210605031751680)


def advance(a, b, eps, state):
    u, v, e = state
    N = isqrt(u*u+v*v)+1
    return ((u*u-v*v)//S+a, (2*u*v)//S+b,
            ((2*N+e)*e)//S+eps+3)


def escape_band(lo, hi, steps):
    mid = (lo+hi)//2
    eps = max(mid-lo, hi-mid)
    state = (0, 0, 0)
    for k in range(1, steps+1):
        state = advance(WALL_RE, mid, eps, state)
        u, v, e = state
        margin = isqrt(u*u+v*v)-e-5*S
        if margin > 0:
            return k, margin
        if e > 2*S:
            return None
    return None


def certify_wall():
    todo = [(S//16, 3*S//16, 0)]
    leaves = []
    while todo:
        lo, hi, depth = todo.pop()
        result = escape_band(lo, hi, 54)
        if result is not None:
            leaves.append((lo, hi, depth, *result))
        else:
            assert depth < 16 and lo < (lo+hi)//2 < hi
            mid = (lo+hi)//2
            todo.extend([(mid, hi, depth+1), (lo, mid, depth+1)])
    leaves.sort()
    assert leaves[0][0] == S//16 and leaves[-1][1] == 3*S//16
    assert all(x[1] == y[0] for x, y in zip(leaves, leaves[1:]))
    return {"intervals": len(leaves), "max_depth": max(x[2] for x in leaves),
            "max_escape_step": max(x[3] for x in leaves),
            "minimum_positive_escape_margin": str(Q(min(x[4] for x in leaves), S))}


def qpoint(p):
    return tuple(Q(x, S) for x in p)


def f(c, z):
    u, v = z
    return u*u-v*v+c[0], 2*u*v+c[1]


def norm_sq(z):
    return z[0]**2+z[1]**2


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def certify_trap(c, w, n, p, R, U, V):
    c0, w0 = qpoint(c), qpoint(w)
    z = f(c0, w0)
    zret = z if p == 1 else f(c0, z)
    E = Q(1, 10**11)
    assert norm_sq(w0) <= U*U
    assert norm_sq(z) <= V*V
    assert norm_sq(sub(zret, w0)) <= E*E
    D = (2*U+R)*R
    bound = E+(D if p == 1 else (2*V+D)*D)
    assert bound < R
    state = (0, 0, 0)
    for _ in range(n):
        state = advance(*c, 0, state)
    u, v, e = state
    hit = Q(isqrt((u-w[0])**2+(v-w[1])**2)+1+e, S)
    assert hit <= R
    return {"entry_step": n, "return_period": p, "disk_radius": str(R),
            "entry_upper": str(hit), "return_upper": str(bound)}


def check():
    wall = certify_wall()
    a = certify_trap(A, WA, 1312, 1, Q(1,512), Q(49813,100000), Q(49813,100000))
    b = certify_trap(B, WB, 366, 2, Q(1,256), Q(74747,250000), Q(820079,1000000))
    x,y=qpoint(A),qpoint(B)
    assert x == (Q(-47,64),Q(1,8)) and y == (Q(-101,128),Q(1,8))
    assert x[0] > Q(-3,4) > y[0] and x[1] == y[1]
    assert x[0]-y[0] == Q(7,128) < Q(1,16)
    assert x[1]-Q(1,16)==Q(1,16) and x[1]+Q(1,16)==Q(3,16)
    print(json.dumps({"wall":wall,"cardioid_side_trap":a,"bulb_side_trap":b,
        "carrier_clock":54,"window_radius":"1/16","endpoint_gap":"7/128",
        "scope":"continuous wall and both actual bounded orbits; finite obstruction, not an MLC verdict"},sort_keys=True))


if __name__ == '__main__':
    check()
