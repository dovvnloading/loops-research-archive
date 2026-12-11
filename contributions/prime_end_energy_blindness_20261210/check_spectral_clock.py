"""Exact rational regression of the spectral/physical clock comparison."""
from fractions import Fraction as Q


def root_in_interval(base, degree, lo, hi):
    """Check an algebraic root interval by integer powers, not floating logs."""
    assert hi >= 0
    assert max(lo, 0)**degree <= base <= hi**degree


def verify():
    cutoffs = dyadic = terms = energy_checks = 0
    for n in range(2, 9):
        a, r = Q(1,n), 1-Q(1, 2**n)
        # Include non-dyadic N and cutoffs on both sides of the physical clock.
        Nset = {2**m for m in range(n+3)} | {3, 5, 7, 13, 31, 65, 2**n-1, 2**n+1}
        Nmax = max(Nset)
        d, rpow, P = a, r, Q(0)
        E = Q(0)
        Q2 = Q(0)
        D = Q(0)
        ps = {}
        for j in range(1, Nmax+1):
            assert 0 <= j*d <= a
            b = d*rpow
            S = 1-P
            p = j*b
            defect = a*S-p
            assert 0 <= defect <= a*j*(1-r)
            D += defect*b
            Q2 += b*b
            E += (j-1)*b*b
            P += b
            assert E == a/2*(1-(1-P)**2)-(1-a/2)*Q2-D
            d *= (j-a)/Q(j+1)
            rpow *= r
            if j in Nset:
                ps[j] = (P,E)
        terms += Nmax
        for N, (P,E) in ps.items():
            assert E <= 3*a/8
            t = 1-Q(1,N)
            assert N*(1-t)==1
            root_in_interval(1-r*t, n, 1-P-a, 1-P+a)
            cutoffs += 1
            if N & (N-1)==0:
                m = N.bit_length()-1
                root_in_interval(Q(1,2**min(n,m)), n, 1-P-2*a, 1-P+2*a)
                dyadic += 1
                # |E - a/2*(1-C^2)| <= 5*a^2; C^n=2^-min(n,m).
                root_in_interval(Q(1,2**(2*min(n,m))),n,1-2*E/a-10*a,1-2*E/a+10*a)
                energy_checks += 1
    print(f"Verified {terms} rational coefficients, {cutoffs} Abel cutoffs, {dyadic} dyadic profiles; {energy_checks} energy-clock estimates; all root inequalities and telescopes exact.")

if __name__ == '__main__':
    verify()
