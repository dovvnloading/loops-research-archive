"""Exact finite regressions for the terminal estimate and mark test."""
from fractions import Fraction
from itertools import product


def check_capacity():
    count = 0
    for period in range(2, 13):
        for word in product((0, 1), repeat=period):
            b = sum(word)
            if not 0 < b < period:
                continue
            cyc = word + word
            for offset in range(period):
                assert not all(cyc[offset:offset + b + 1])
                count += 1
        for b in range(1, period):
            sharp = (1,) * b + (0,) * (period - b)
            assert all(sharp[:b]) and not all(sharp[:b + 1])
            assert all(((1,) * period)[:period])  # no unused place when b=P
    return count


def check_portrait():
    pair = (3, 4)
    cycle = []
    while pair not in cycle:
        cycle.append(pair)
        pair = tuple(2 * n % 15 for n in pair)
    assert cycle == [(3, 4), (6, 8), (12, 1), (9, 2)] and pair == cycle[0]
    a, b = map(lambda n: Fraction(n, 15), pair)
    branches = [((a + k) / 16, (b + k) / 16) for k in range(16)]
    retained = [(u, v) for u, v in branches if a <= u < v <= b]
    assert retained == [(a, Fraction(49, 240)), (Fraction(63, 240), b)]


def check_reverse_step():
    # An abstract finite two-sheet map. The check concerns only the
    # central inverse identity, with no claim of dynamical realization.
    points = set(range(-3, 4))
    cases = set()
    for flags in product((0, 1), repeat=6):
        mark = {0} | {x for x, flag in zip(sorted(points - {0}), flags) if flag}
        image = {abs(x) for x in mark}
        for flags_v in product((0, 1), repeat=3):
            target = image | {x for x, flag in enumerate(flags_v, 1) if flag}
            onto = target == image
            symmetric = mark == {-x for x in mark}
            full = {x for x in points if abs(x) in target} == mark
            assert full == (symmetric and onto)
            cases.add((symmetric, onto))
    assert len(cases) == 4


if __name__ == "__main__":
    rotations = check_capacity()
    check_portrait()
    check_reverse_step()
    print(f"Checked {rotations} cyclic starts, sharp threshold, period-four "
          "angles and all four symmetry/surjectivity cases.")
