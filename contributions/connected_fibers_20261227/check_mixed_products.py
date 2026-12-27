"""Mixed products D_n(c, c) and sums Q_n(c, c) at the limit of period doubling.

Numerical observation in decimal arithmetic, not a proof.  Standard library only.
"""
from decimal import Decimal, getcontext

getcontext().prec = 80


def orbit_and_derivative(c, n):
    """Value and parameter derivative of the n-th iterate of the critical point."""
    x = d = Decimal(0)
    for _ in range(n):
        d = 2 * x * d + 1
        x = x * x + c
    return x, d


def period_doubling_limit(last=13):
    """Centers of period 2^k by Newton's method, then one extrapolation step."""
    delta = Decimal("4.66920160910299067")
    centers = [Decimal(0), Decimal(-1)]
    for k in range(2, last + 1):
        c = centers[-1] + (centers[-1] - centers[-2]) / delta
        for _ in range(60):
            x, d = orbit_and_derivative(c, 2 ** k)
            step = x / d
            c -= step
            if abs(step) < Decimal(10) ** -70:
                break
        else:
            raise SystemExit(f"no convergence for period 2^{k}")
        centers.append(c)
    return centers[-1] + (centers[-1] - centers[-2]) / (delta - 1)


def main():
    c = period_doubling_limit()
    print("c =", str(c)[:18])
    x, product, total = Decimal(0), Decimal(1), Decimal(1)
    at_power, before_power = [], []
    for n in range(1, 1025):
        x = x * x + c
        product *= 2 * x
        total += 1 / product
        if n >= 64 and n & (n - 1) == 0:
            at_power.append(product)
        if n >= 63 and n & (n + 1) == 0:
            before_power.append(product * total)
        if n & (n - 1) == 0 or n & (n + 1) == 0:
            print(f"n = {n:4d}  D = {product:12.4f}  Q = {total:8.4f}  D*Q = {product * total:10.3f}")
    assert all(abs(d + Decimal("3.0553")) < Decimal("0.001") for d in at_power)
    ratios = [abs(b / a) for a, b in zip(before_power, before_power[1:])]
    assert all(Decimal("1.8") < r < Decimal("1.9") for r in ratios), ratios
    print("PASS: D stays near -3.0553 at n = 2^k, and D*Q grows at n = 2^k - 1")


if __name__ == "__main__":
    main()
