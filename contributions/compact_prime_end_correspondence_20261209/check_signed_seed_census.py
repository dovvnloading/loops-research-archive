#!/usr/bin/env python3
"""Exact signed grand-orbit census for rational angular inventories.

This is an arithmetic interface, not a proof of native sector realization.
An input seed (angle, sign) means its singleton side has independently
been proved. Signs are -1 and +1. All arithmetic is exact Fraction/int.
"""
from fractions import Fraction as F


def angle(x):
    return F(x) % 1


def double(x):
    return angle(2 * x)


def periodic_core(x):
    x = angle(x)
    a = 0
    while x.denominator % 2 == 0:
        x = double(x)
        a += 1
    return a, x


def orbit_key(x):
    _, y = periodic_core(x)
    cycle = [y]
    z = double(y)
    while z != y:
        cycle.append(z)
        z = double(z)
    return min(cycle)


def reflection_clock(x):
    """Return m,n,k with 2^m*x = -2^n*x+k, or None iff impossible."""
    x = F(x)
    a, y = periodic_core(x)
    q = y.denominator
    v = 1 % q
    target = (-1) % q
    for t in range(q):
        if v == target:
            m, n = a + t, a
            k = (2**m + 2**n) * x
            assert k.denominator == 1
            return m, n, int(k)
        v = 2 * v % q
        if v == 1 % q:
            break
    return None


def missing_signs(endpoints, seeds, real_symmetric=False):
    """Exact missing signed periodic classes under grand-orbit and optional
    real reflection transport. Does not assert that input seeds exist."""
    have = set()
    for x, s in seeds:
        assert s in (-1, 1)
        have.add((orbit_key(x), s))
        if real_symmetric:
            have.add((orbit_key(-F(x)), -s))
    need = {(orbit_key(x), s) for x in endpoints for s in (-1, 1)}
    return need - have


def main():
    checked = 0
    for q in range(1, 128):
        for p in range(q):
            x = F(p, q)
            cert = reflection_clock(x)
            assert (cert is not None) == (orbit_key(x) == orbit_key(-x))
            if cert is not None:
                m, n, k = cert
                assert 2**m * x == -2**n * x + k
            checked += 1

    # The source q=2 portrait has dividing rays 1/3 and 2/3.
    # Every depth-a pullback has odd reduced denominator three.
    preimages = 0
    for a in range(13):
        endpoints = [F(p, 3 * 2**a) for p in range(3 * 2**a) if p % 3]
        for x in endpoints:
            assert (2**(a + 1) + 2**a) * x == x * (3 * 2**a)
            assert reflection_clock(x) is not None
            preimages += 1
        assert not missing_signs(endpoints, [(F(1, 3), -1)], True)
        assert missing_signs(endpoints, [(F(1, 3), -1)]) == {(F(1, 3), 1)}

    # Opposite signs may lie in different doubling grand orbits.
    # 2^j mod 7 cycles through 1,2,4, not 6.
    assert reflection_clock(F(1, 7)) is None
    assert orbit_key(F(1, 7)) != orbit_key(F(6, 7))
    assert missing_signs([F(1, 7)], [(F(1, 7), -1)], True) == {(F(1, 7), 1)}
    assert not missing_signs([F(1, 7)], [(F(2, 7), -1), (F(4, 7), 1)])

    print(f"Verified {checked} rational reflection cases and {preimages} "
          "dyadic-thirds preimage occurrences; exact signed census and 1/7 obstruction.")


if __name__ == "__main__":
    main()
