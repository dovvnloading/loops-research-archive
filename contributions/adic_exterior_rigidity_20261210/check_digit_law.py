#!/usr/bin/env python3
"""Exact modular verification of the exterior digit law, not its proof."""
from collections import Counter
from math import comb

def valuation2(x):
    if x == 0:
        raise AssertionError('zero residue cannot certify a valuation')
    return (x & -x).bit_length() - 1

def audit(m):
    mod = 1 << (m+1)
    p = [0, 1]
    for j in range(m):
        q = [0]*(2*len(p)-1)
        for i, a in enumerate(p):
            if a:
                q[2*i] += a*a
                for l in range(i+1,len(p)):
                    q[i+l] += 2*a*p[l]
        q[1] += 1
        p = [a % mod for a in q]
        assert all(valuation2(a) == k.bit_count()-1 for k,a in enumerate(p) if k)
    r = p[::-1]
    jets = [0]*(1<<m)
    for k in range(1,len(jets)):
        jets[k] = (k*r[k] - sum(r[i]*jets[k-i] for i in range(1,k))) % mod
        assert valuation2(jets[k]) == m-k.bit_count(), (m,k,jets[k])
    counts = Counter(m-valuation2(jets[k]) for k in range(1,len(jets)))
    assert counts == Counter({j:comb(m,j) for j in range(1,m+1)})
    assert sum(2**(m-valuation2(jets[k])) for k in range(1,len(jets))) == 3**m-1
    print(f'EXTERIOR_BINARY_DIGIT_LAW_PASS: m={m}; {len(jets)-1} stabilized jets; {sum(2**j for j in range(1,m+1))} forward coefficients; exact binomial histogram and norm sum')
    print('histogram:', sorted(counts.items()))

if __name__ == '__main__':
    audit(12)
