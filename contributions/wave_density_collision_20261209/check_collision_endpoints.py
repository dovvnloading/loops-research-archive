"""Exact finite extremal examples for the two width bounds in NOTE.md.

Rows are target cells of unit area, columns their covering sheets. For a
nonnegative array v, the source width is w = sum(v^2) in both models.

1. Require <v,u> > w for u >= 0 and <sum_sheets v,y> > w for y >= 0.
   Cauchy-Schwarz gives the minimum norm in each closed half-space.
   The target minimizer is w A / <A,A> for A = sum_sheets v.
2. Require u > v and y > max_sheets v coordinatewise. The minima in the
   closures are v and max_sheets v.

In both examples repeating y on each sheet is admissible on the source,
and taking the row maximum of u is admissible on the target. Strict
constraints intentionally exclude the minimizing representatives.
"""
from fractions import Fraction as Q
from itertools import product


def dot(xs, ys):
    return sum(x * y for x, y in zip(xs, ys, strict=True))


def energy(xs):
    return dot(xs, xs)


def check(rows):
    d = len(rows[0])
    v = tuple(x for row in rows for x in row)
    a = tuple(map(sum, rows))
    b = tuple(map(max, rows))
    w = energy(v)
    if not w:
        assert energy(a) == energy(b) == 0
        return

    collision = energy(a) - w
    residual = w - energy(b)
    assert collision == 2 * sum(
        row[i] * row[j] for row in rows for i in range(d) for j in range(i)
    )
    assert (collision == 0) == (residual == 0) == all(
        sum(x > 0 for x in row) <= 1 for row in rows
    )
    assert (energy(a) == d * w) == all(len(set(row)) == 1 for row in rows)

    # The lower and upper bounds are attained in different models.
    lower_min = tuple(Q(w * x, energy(a)) for x in a)
    assert dot(a, lower_min) == w == dot(v, tuple(y for y in lower_min for _ in range(d)))
    assert dot(a, b) >= w
    lower, upper = energy(lower_min), energy(b)
    assert lower == Q(w * w, w + collision)
    assert upper == w - residual
    assert Q(w, d) <= lower <= upper <= w
    assert (lower == w) == (upper == w) == (collision == 0)
    assert (lower == Q(w, d)) == (upper == Q(w, d)) == (energy(a) == d * w)

    for t in (lower, upper):
        assert residual <= w - t <= Q(w * collision, w + collision) <= collision


def main():
    cases = 0
    # One sheet, the quadratic step, and a third sheet that forces
    # accounting for more than a single pair. Include zeros and unequal loads.
    for degree in (1, 2, 3):
        fibers = tuple(product((0, 1, 2), repeat=degree))
        for rows in product(fibers, repeat=2):
            check(rows)
            cases += 1
    print(f"PASS: {cases} exact two-cell arrays, both extremal models and degree endpoints.")


if __name__ == "__main__":
    main()
