"""Exact Gaussian-rational stress test of the phase-independent Abel estimate."""
from fractions import Fraction as Q
from random import Random


def normsq(z):
    return z[0]*z[0] + z[1]*z[1]


def check():
    rng = Random(356)
    tests = sharp = 0
    for N in (1,2,3,5,8,13,16,31,64):
        t=1-Q(1,N)
        for M in (0,1,N,2*N,4*N):
            kernel=[(1-t**j if j<=N else -t**j) for j in range(1,N+M+1)]
            lo=sum(kernel[j-1]**2/j for j in range(1,N+1))
            hi=sum(kernel[j-1]**2/j for j in range(N+1,N+M+1))
            assert lo<=1 and hi<=1
            coeffs=[[(h/j,2*h/j) for j,h in enumerate(kernel,1)]]
            for _ in range(6):
                coeffs.append([(Q(rng.randrange(-5,6),j+1),Q(rng.randrange(-5,6),j+2)) for j in range(1,N+M+1)])
            for idx,c in enumerate(coeffs):
                Z=(sum(h*z[0] for h,z in zip(kernel,c)),sum(h*z[1] for h,z in zip(kernel,c)))
                E=sum(j*normsq(z) for j,z in enumerate(c,1))
                assert normsq(Z)<=2*E
                assert normsq(Z)<=(lo+hi)*E
                tests+=1
                if idx==0:
                    assert normsq(Z)==(lo+hi)*E
                    sharp+=1
    print(f'Verified {tests} complex coefficient sequences, including {sharp} exact weighted-Cauchy-Schwarz saturators.')

if __name__=='__main__':
    check()
