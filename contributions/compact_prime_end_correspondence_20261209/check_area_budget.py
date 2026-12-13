#!/usr/bin/env python3
"""Exact rational block certificates for the conditional area-gap theorem.

Input s and tau are certified geometric inputs; this script does not
certify a native collar, infer a seed from ray landing, or use floats.
With --h-min/--ell-min/--E it derives a chart-relative tau from the
written exterior-band bound, still conditional on the supplied s.
"""
from argparse import ArgumentParser
from fractions import Fraction as F


def koebe(s):
    assert 0 < s < 1
    m = (1-s)/(1+s)**3
    M = (1+s)/(1-s)**3
    l = m*(1-s*s)/(4*(1+s*s))
    return m, M, l


def exterior_gap_tau(s, h_min, ell_min, E):
    assert h_min > 0 and ell_min > 0 and E >= 1
    eps = min(3*h_min/16, ell_min, F(1))
    physical = eps*(h_min/(2+h_min))**5/(192*E)
    m, M, l = koebe(s)
    sp = (1+s)/2
    _, Mp, _ = koebe(sp)
    tau = min((sp-s)/(2*s), physical*l/Mp, F(1,2))
    return tau


def certificate(s, tau):
    assert 0 < tau <= F(1,2)
    m, M, l = koebe(s)
    R, K = M/m, M/l
    eta = (tau/R)**2
    assert 0 < eta < 1
    N = (eta.denominator+eta.numerator-1)//eta.numerator
    k = 0
    while eta*2**k < 4*K**4:
        k += 1
    assert N*eta >= 1 and eta*2**k >= 4*K**4
    assert k >= 1
    # Bernoulli -> (1-eta)^N <= 1/2, hence the exact dyadic
    # theorem certifies length L=N*k without expanding giant powers.
    return eta, K, N, k, N*k


def self_test():
    checked = 0
    for q in range(2, 15):
        for p in range(1, q):
            s = F(p,q)
            for tau in (F(1,2), F(1,5), F(1,20)):
                eta, K, N, k, L = certificate(s,tau)
                assert L == N*k
                assert K >= 1 and eta < 1
                checked += 1
            tau = exterior_gap_tau(s,F(1,16),F(1,96),F(3))
            assert tau > 0
            certificate(s,tau)
            checked += 1
    print(f"PASS: {checked} exact conditional coefficient/block certificates.")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--s", type=F)
    ap.add_argument("--tau", type=F)
    ap.add_argument("--h-min", type=F)
    ap.add_argument("--ell-min", type=F)
    ap.add_argument("--E", type=F)
    args = ap.parse_args()
    if args.s is None:
        self_test()
        return
    if args.tau is not None:
        tau = args.tau
    else:
        if args.h_min is None or args.ell_min is None or args.E is None:
            ap.error("s requires either tau or h-min, ell-min, E")
        tau = exterior_gap_tau(args.s,args.h_min,args.ell_min,args.E)
    eta,K,N,k,L = certificate(args.s,tau)
    print("CONDITIONAL certificate (not a proof of geometric inputs)")
    for name,value in (("tau",tau),("eta",eta),("K",K),("N",N),("k",k),("L",L)):
        print(f"{name} = {value}")


if __name__ == "__main__":
    main()
