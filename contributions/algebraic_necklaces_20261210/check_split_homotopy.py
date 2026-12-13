"""Exact integer resultants and derivative products of the actual split homotopy."""
from itertools import combinations
import sympy as S
x = S.symbols('x')

def v2(z):
    z=abs(int(z)); assert z
    return (z&-z).bit_length()-1

def main():
    P=S.Poly(0,x,domain=S.ZZ)
    total=disc=0
    for n in range(1,7):
        P=P**2+S.Poly(x,x,domain=S.ZZ)
        d=P.degree(); D=2*d
        for R in [4,16,36]:
            F={t:P**2+t*S.Poly(x,x,domain=S.ZZ)-R for t in [-2,-1,0,1,2]}
            for t,u in combinations(F,2):
                res=S.resultant(F[t],F[u]); assert res==-R*(u-t)**D,(n,R,t,u,res)
                total+=1
        for t in [-1,0,1]:
            F=P**2+t*S.Poly(x,x,domain=S.ZZ)-16
            disc_t=S.discriminant(F)
            assert v2(disc_t)==(3*D if t==0 else 0),(n,t,v2(disc_t))
            disc+=1
        print(n,D,'resultant/discriminant tests passed')
    print('SPLIT_HOMOTOPY_PASS',total,'exact resultants;',disc,'exact discriminants')
if __name__=='__main__': main()
