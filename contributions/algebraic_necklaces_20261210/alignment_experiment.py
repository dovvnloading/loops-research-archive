"""Numerical continuation of actual P_n-16 roots; NOT certified root isolation."""
import numpy as np
from math import pi

R=16.0

def pd(c,n):
    z=0j; dz=0j
    for _ in range(n):
        dz=2*z*dz+1
        z=z*z+c
    return z,dz

def positive(n):
    lo,hi=0.,16.
    for _ in range(65):
        m=(lo+hi)/2
        z=0.
        for _ in range(n):
            z=z*z+m
            if z>R: break
        if z<R: lo=m
        else: hi=m
    return (lo+hi)/2

def necklace(n,substeps):
    d=2**(n-1)
    c=complex(positive(n)); start=c
    out=[c]; last=complex(R)
    for k in range(1,d*substeps+1):
        t=2*pi*(k%substeps)/substeps
        target=R*np.exp(1j*t)
        z,dz=pd(c,n)
        c+=(target-last)/dz
        for _ in range(20):
            z,dz=pd(c,n)
            if abs(z-target)<1e-11: break
            c-=(z-target)/dz
        assert abs(pd(c,n)[0]-target)<1e-6,(n,k,pd(c,n)[0]-target)
        last=target
        if k%substeps==0 and k<d*substeps: out.append(c)
    a=np.array(out)
    assert abs(c-start)<1e-7
    if d>1:
        dist=abs(a[:,None]-a[None,:]); np.fill_diagonal(dist,np.inf)
        assert dist.min()>1e-9
    return a

def main():
    roots={n:necklace(n,48) for n in range(2,10)}
    for n,a in roots.items():
        assert np.max(np.abs(a-necklace(n,96)))<1e-7
    print('n  roots_child  aligned_total   optimal_shift  reverse_min_mean  plus_harm  minus_harm')
    checks=0
    for n in range(2,9):
        p,q=roots[n],roots[n+1]; d=len(p); D=len(q)
        j=np.arange(D)//2
        w=np.exp(-2j*pi*np.arange(D)/D)
        A=np.mean(w*p[j]); C=np.mean(w*q)
        Aneg=np.mean(w*p[(-j)%d])
        E0=np.sum(abs(q-p[j])**2)
        Es=[]; Rs=[]
        for s in range(d):
            shifted=p[(j+s)%d]; rev=p[(-j+s)%d]
            Es.append(float(np.sum(abs(q-shifted)**2)))
            Rs.append(float(np.mean(abs(q-rev)**2)))
            zeta=np.exp(-2j*pi*s/d)
            assert abs(np.mean(w*shifted)*zeta-A)<1e-9
            assert abs(np.mean(w*rev)-zeta*Aneg)<1e-9
            assert abs(1-zeta)**2*abs(A)**2 <= 2*(E0+Es[-1])/D+1e-10
            assert (abs(C)-abs(Aneg))**2<=Rs[-1]+1e-10
            checks+=1
        a=np.mean(p*np.exp(-2j*pi*np.arange(d)/d)); b=np.mean(p*np.exp(2j*pi*np.arange(d)/d))
        print(n,D,f'{E0:.9f}',np.argmin(Es),f'{min(Rs):.9f}',f'{abs(a):.9f}',f'{abs(b):.9f}')
    print('NUMERICAL_PHASE_ALIGNMENT_PASS',checks,'dihedral shifts at two continuation resolutions')
if __name__=='__main__': main()
