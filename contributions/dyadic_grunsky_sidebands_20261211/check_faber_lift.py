"""Exact polynomial and normalized Laurent checks for the multiple-clock lift."""
from fractions import Fraction as Q
from collections import defaultdict
from math import comb
def add(a,b,sign=1):
    o=dict(a)
    for i,x in b.items():
        o[i]=o.get(i,Q(0))+sign*x
        if not o[i]: del o[i]
    return o
def mul(a,b,cap=None):
    o=defaultdict(Q)
    for i,x in a.items():
        for j,y in b.items():
            if cap is None or i+j<=cap: o[i+j]+=x*y
    return {i:x for i,x in o.items() if x}
def shift(a,n):return {i+n:x for i,x in a.items()}
def scale(a,s):return {i:x*s for i,x in a.items() if x*s}
def dynamic_h(kmax):
    h=[{0:Q(1)}]
    for k in range(1,kmax+1):
        a=dict(h[k//2]) if k%2==0 else {}
        for i in range(1,k):a=add(a,mul(h[i],h[k-i]),-1)
        if k==1:a=add(a,{1:Q(1)},-1)
        h.append(scale(a,Q(1,2)))
    return h
def smul(a,b,cap):
    o={}
    for i,x in a.items():
        for j,y in b.items():
            if i+j<=cap:o[i+j]=add(o.get(i+j,{}),mul(x,y))
    return {i:x for i,x in o.items() if x}
def sadd(a,b,sign=1):
    o=dict(a)
    for i,x in b.items():o[i]=add(o.get(i,{}),x,sign)
    return {i:x for i,x in o.items() if x}
def sscale(a,p,sh,cap):
    return {i+sh:mul(x,p) for i,x in a.items() if i+sh<=cap and p and x}
def dyn_rows(qmax,order):
    h=dynamic_h(order//2)
    B={2*k:v for k,v in enumerate(h) if v}
    powers=[{0:{0:Q(1)}}]
    F=[{0:{0:Q(1)}}]; R=[{0:{0:Q(1)}}]
    checks=0
    for q in range(1,qmax+1):
        powers.append(smul(powers[-1],B,order))
        f={q:{0:Q(1)}}; r=dict(powers[q])
        for i in range(q):
            a=powers[q].get(q-i,{})
            f=sadd(f,sscale(F[i],a,0,q),-1)
            r=sadd(r,sscale(R[i],a,q-i,order),-1)
        F.append(f);R.append(r)
        assert f[q]=={0:Q(1)}
        assert all(i+2*j<=q for i,p in f.items() for j in p)
        assert all(2*j<=n for n,p in r.items() for j in p)
        assert r[0]=={0:Q(1)} and not any(0<n<=q for n in r)
        check={}
        for i,p in f.items():check=sadd(check,sscale(powers[i],p,q-i,order))
        assert r==check
        checks+=order+1
    for q in range(1,qmax//2+1):
        expected={2*n:p for n,p in R[q].items() if 2*n<=order}
        assert R[2*q]==expected
        composed={}
        for i,p in F[q].items():
            for j in range(i+1):
                mon=shift(scale(p,Q(comb(i,j))),i-j)
                composed[2*j]=add(composed.get(2*j,{}),mon)
        assert F[2*q]=={i:p for i,p in composed.items() if p}
    for q in range(1,qmax+1):
        for m in range(1,qmax+1):
            assert scale(R[q].get(q+m,{}),Q(m)) == scale(R[m].get(m+q,{}),Q(q))
            if q%2 != m%2: assert not R[q].get(q+m,{})
    for q in range(1,qmax+1):
        ev={n:sum(x*(-2)**j for j,x in p.items()) for n,p in R[q].items()}
        assert {n:x for n,x in ev.items() if x}=={0:Q(1),2*q:Q(1)}
    return F,R,checks
def parameter_coefficients(order):
    layers=(order+3).bit_length()+1
    beta=[[Q(1)] for _ in range(layers)]
    for m in range(1,order+1):
        for k in range(layers-1,0,-1):
            gap=(1<<k)-1
            if m<gap:v=Q(0)
            else:v=(beta[k][m]-beta[0][m-gap]-sum((beta[k-1][a]*beta[k-1][m-a] for a in range(gap,m-gap+1)),Q(0)))/2
            beta[k-1].append(v)
        beta[-1].append(Q(0))
    return {i:x for i,x in enumerate(beta[0]) if x}
def param_rows(qmax,order,F,R):
    C=parameter_coefficients(order)
    assert [C.get(i,0) for i in range(4)]==[Q(1),Q(-1,2),Q(1,8),Q(-1,4)]
    cp=[{0:Q(1)}]
    for _ in range(order//2+qmax):cp.append(mul(cp[-1],C,order))
    def p_eval(p,sh):
        a={}
        for j,v in p.items():
            assert sh>=j
            a=add(a,shift(scale(cp[j],v),sh-j))
        return {i:x for i,x in a.items() if i<=order}
    U=C;d=1;cases=checks=0
    for _ in range(4):
        U=add(mul(U,U,order),shift(C,2*d-1));U={i:x for i,x in U.items() if i<=order};d*=2
        for e in (2,4,8,16):
            if d+e<=order: assert U.get(d+e,Q(0)) == (Q(1,4) if d==e else 0)
        up=[{0:Q(1)}]
        for q in range(1,qmax+1):up.append(mul(up[-1],U,order))
        for q in range(1,qmax+1):
            if 2*d-1<=q or q*d>=order:continue
            direct={}
            for i,p in F[q].items():direct=add(direct,mul(up[i],p_eval(p,(q-i)*d),order))
            predicted={}
            for n,p in R[q].items():
                if n*d-max(p)>order:continue
                predicted=add(predicted,p_eval(p,n*d))
            assert direct==predicted,(d,q)
            assert direct[0]==1 and not any(0<n<=q*d for n in direct),(d,q)
            cases+=1;checks+=order+1
    return cases,checks
def main():
    qmax,order=8,72
    F,R,checks=dyn_rows(qmax,order)
    cases,checks2=param_rows(qmax,order,F,R)
    print(f'{checks} normalized dynamical row coefficients; {qmax//2} exact doubled Faber polynomials/rows; {qmax} Chebyshev rows; {cases} parameter-clock cases and {checks2} normalized composition coefficients.')
if __name__=='__main__':main()
