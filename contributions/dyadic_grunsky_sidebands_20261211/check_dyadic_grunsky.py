"""Exact rational regression: independent forward orbit and inverse-germ recursions."""
from fractions import Fraction as Q

def mul(a, b, degree):
    out = [Q(0)] * (degree + 1)
    for i, x in enumerate(a[:degree+1]):
        if x:
            for j, y in enumerate(b[:degree+1-i]):
                if y:
                    out[i+j] += x*y
    return out

def parameter_coefficients(order):
    # Jungreis / Ewing–Schober beta recurrence for t*Psi(1/t).
    layers = (order+3).bit_length()+1
    beta = [[Q(1)] for _ in range(layers)]
    for m in range(1, order+1):
        for k in range(layers-1, 0, -1):
            gap = (1<<k)-1
            if m < gap:
                v = Q(0)
            else:
                conv = sum((beta[k-1][a]*beta[k-1][m-a]
                            for a in range(gap,m-gap+1)), Q(0))
                v = (beta[k][m]-beta[0][m-gap]-conv)/2
            beta[k-1].append(v)
        beta[-1].append(Q(0))
    return beta[0]

def dynamic_polynomials(count):
    h = [[Q(1)]]
    for k in range(1,count+1):
        p = [Q(0)]*(k+1)
        if k%2 == 0:
            for j,x in enumerate(h[k//2]):
                p[j] += x
        for i in range(1,k):
            for j,x in enumerate(mul(h[i],h[k-i],k)):
                p[j] -= x
        if k == 1:
            p[1] -= 1
        h.append([x/2 for x in p])
    return h

def run():
    order,count = 128,48
    C = parameter_coefficients(order)
    assert C[:4] == [Q(1),Q(-1,2),Q(1,8),Q(-1,4)]
    h = dynamic_polynomials(count)
    assert h[1] == [0,Q(-1,2)]
    assert h[2] == [0,Q(-1,4),Q(-1,8)]
    for k in range(1,count+1):
        l=h[k][-1]
        assert l < 0
        assert k*k*(2*k-1)*l*l >= (1+Q(1,k))/8
        if k < count:
            assert 2*(k+1)*h[k+1][-1] == (2*k-1)*l
    powers=[[Q(1)]+[Q(0)]*order]
    for k in range(1,count+1):
        powers.append(mul(powers[-1],C,order))
    H=[]
    for k,p in enumerate(h):
        a=[Q(0)]*(order+1)
        for i,x in enumerate(p):
            if x:
                for j in range(order+1-(k-i)):
                    a[j+k-i] += x*powers[i][j]
        H.append(a)
        assert a[0] == p[-1]
    U,d=C[:],1
    total=0
    for _ in range(6):
        U=mul(U,U,order)
        for j in range(2*d-1,order+1):
            U[j] += C[j-(2*d-1)]
        d *= 2
        predicted=[Q(1)]+[Q(0)]*order
        for k in range(1,count+1):
            shift=(2*d-1)*k
            if shift>order:
                break
            for j in range(order+1-shift):
                predicted[shift+j] += H[k][j]
        assert (2*d-1)*(count+1)>order
        assert U==predicted, f"d={d}: coefficient mismatch"
        assert all(x==0 for x in U[1:d+1])
        total += order+1
        print(f"d={d}: {order+1} exact coefficients agree")
    print(f"{total} exact coefficient comparisons; {count} energy floors")

if __name__ == '__main__':
    run()
