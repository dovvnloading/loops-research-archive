"""Exact finite ray-cut certificate for the primitive period-five tuned tip.

The analytic realization, and its precise external theorem inputs, are in
NOTE.md. This checker verifies the rational combinatorics, not complex ray
landing or a kernel proof.
"""
from fractions import Fraction as F
from itertools import combinations

def between(x, a, b):
    return 0 < (x-a) % 1 < (b-a) % 1

def lift_pair(pair, tau):
    result = []
    for s in range(2):
        a = (tau/2 + F(s,2)) % 1
        b = (a + F(1,2)) % 1
        lifts = []
        for t in pair:
            choices = [v for v in (t/2,(t+1)/2) if between(v,a,b)]
            assert len(choices) == 1
            lifts.append(choices[0])
        result.append(tuple(sorted(lifts)))
    return result

def unlinked(pairs):
    for (a,b),(c,d) in combinations(pairs,2):
        assert len({a,b,c,d}) == 4
        assert between(c,a,b) == between(d,a,b)

def graph_faces(depth,tau):
    pairs = {(F(1,3),F(2,3))}
    for _ in range(depth):
        pairs = {q for p in pairs for q in lift_pair(p,tau)}
        unlinked(pairs)
    assert len(pairs) == 2**depth
    pairs = sorted(pairs)
    vertices = sorted({t for p in pairs for t in p})
    assert len(vertices) == 2**(depth+1)
    signature = lambda x: tuple(a < x%1 < b for a,b in pairs)
    faces = {}
    for a,b in zip(vertices,vertices[1:]+[vertices[0]+1]):
        faces.setdefault(signature((a+b)/2),[]).append((a,b))
    assert len(faces) == 2**depth + 1
    assert all(tau/2 not in p and (tau+1)/2 not in p for p in pairs)
    return faces, signature

def contained(face,root):
    return all(any(l <= a and b <= r for l,r in root) for a,b in face)

def attaches(face,theta):
    return any(a%1 == theta or b%1 == theta for a,b in face)

P = [tuple(sorted(F(x,31) for x in p)) for p in
     [(11,12),(22,24),(13,17),(26,3),(21,6)]]
unlinked(P)
for k,p in enumerate(P):
    assert tuple(sorted(2*x%1 for x in p)) == P[(k+1)%5]
    for t in p:
        assert 32*t%1 == t and all(2**j*t%1 != t for j in range(1,5))
arcs = sorted((b-a,a,b) for a,b in P) + sorted((1+a-b,b,a) for a,b in P)
short = min(arcs)
assert short == (F(1,31),F(11,31),F(12,31))
assert sum(1 for x in arcs if x[0] == short[0]) == 1
tau = (12+F(11,31))/32
assert tau == F(383,992)
assert F(1,3) < F(11,31) < tau < F(12,31) < F(2,3)
assert (11+F(12,31))/32 == F(353,992)
assert F(2,3) < 2*tau%1 < F(5,6)
assert 8*tau%1 == F(11,124) < F(1,6)

f1,s1=graph_faces(1,tau)
assert f1[s1(tau/2)] == [(F(1,6),F(1,3)),(F(2,3),F(5,6))]
f3,s3=graph_faces(3,tau)
root=f3[s3(tau/2)]
assert root == f3[s3((tau+1)/2)]
assert root == [(F(a,96),F(b,96)) for a,b in [(16,20),(28,32),(64,68),(76,80)]]
f5,s5=graph_faces(5,tau)
L=[f for f in f5.values() if contained(f,root) and attaches(f,F(1,3))]
R=[f for f in f5.values() if contained(f,root) and attaches(f,F(1,6))]
assert len(L) == len(R) == 1
L,R=L[0],R[0]
offL=(1,1,2,0)
offR=(3,3,0,2)
parL=(1,1,2,0)
parR=(3,3,0,2)
for f,off,par in [(L,offL,parL),(R,offR,parR)]:
    lift=[((a+k)/4,(b+k)/4) for (a,b),k in zip(root,off)]
    assert sorted(lift) == f
    assert len(f)==4
    for (a,b),j in zip(lift,par):
        assert root[j][0] <= a < b <= root[j][1]
    assert all(0 < b-a <= F(1,2) for a,b in root)
    for a,b in f+root:
        assert (64*a)%1 in (F(1,3),F(2,3))
        assert (64*b)%1 in (F(1,3),F(2,3))
assert all(parR[parL[parR[parL[j]]]] == 3 for j in range(4))
assert F(76,96) < F(4,5) < F(77,96)
assert F(19,96) < F(1,5) < F(20,96)
assert 4*F(4,5)%1==F(1,5) and 4*F(1,5)%1==F(4,5)
print("PASS: exact period-five portrait, first escape, depth-3/5 ray cuts, parent maps, RLRL reset and alternating interior angles")
