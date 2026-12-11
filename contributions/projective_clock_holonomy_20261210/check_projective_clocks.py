#!/usr/bin/env python3
"""Independent finite-field regression of clock rigidity; not a complex proof."""
from itertools import product
from collections import defaultdict


def frames(p):
    """All PGL(2,F_p) matrices, normalized by the first nonzero entry."""
    for a, b, u, v in product(range(p), repeat=4):
        m = (a, b, u, v)
        if (a*v-b*u) % p and next(x for x in m if x) == 1:
            yield m


def permutation(m, p):
    a, b, u, v = m
    values = []
    for z in range(p+1):
        x, y = (1, 0) if z == p else (z, 1)
        n, d = (a*x+b*y) % p, (u*x+v*y) % p
        values.append(n*pow(d, -1, p) % p if d else p)
    assert len(set(values)) == p+1
    return tuple(values)


def dynamics(c, p):
    return tuple((z*z+c) % p for z in range(p)) + (p,)


def compose(a, b):
    return tuple(a[i] for i in b)


def run(p):
    mats = list(frames(p))
    maps = [permutation(m, p) for m in mats]
    assert len(mats) == p*(p*p-1)
    assert len(set(maps)) == len(mats)
    squares = {x*x % p for x in range(1, p)}
    pair_count = edge_count = two_alias_count = 0
    for c, d in product(range(p), repeat=2):
        fc, fd = dynamics(c, p), dynamics(d, p)
        targets = defaultdict(list)
        for k, N in enumerate(maps):
            targets[compose(N, fc)].append(k)
        edges = [targets.get(compose(fd, M), ()) for M in maps]
        live1 = {i for i, ns in enumerate(edges) if ns}
        live2 = {i for i, ns in enumerate(edges) if any(n in live1 for n in ns)}
        live3 = {i for i, ns in enumerate(edges) if any(n in live2 for n in ns)}
        assert bool(live3) == (c == d), (p, c, d, 'three-edge')
        expected2 = (c == d) or (c != 0 and d != 0 and (d*pow(c, -1, p)) % p in squares)
        assert bool(live2) == expected2, (p, c, d, 'two-edge')
        if c != d and live2:
            two_alias_count += 1
        pair_count += 1
        edge_count += sum(map(len, edges))
    return len(mats), pair_count, edge_count, two_alias_count


if __name__ == '__main__':
    for p in (5, 7, 11):
        n, pairs, edges, aliases = run(p)
        print(f'F_{p}: {n} projective frames; {pairs} ordered parameter pairs; '
              f'{edges} exact edges; {aliases} unequal two-edge aliases; '
              'no unequal three-edge path')
    print('PASS: finite-field regression only; complex theorem requires the proof.')
