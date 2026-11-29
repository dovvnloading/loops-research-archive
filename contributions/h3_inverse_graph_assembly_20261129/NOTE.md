---
ledger: H3_COERCIVITY
result:
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h3-inverse-graph-assembly-20261129"></a>

# Finite-depth inverse graphs and uniform inverse-branch estimates

## Claim

Candidate recorded before formalization. Put F_c(z)=z²+c, P_{c,n}=F_c^n, and
G_n={(c,z,w): P_{c,n}(z)=w}. Construct the actual analytic graphs via
(c,z) ↦ (c,z,P_{c,n}(z)); the parent map is (c,z,w) ↦ (c,F_c(z),w).
For every n, c,d,u,v construct a multiset of paired inverse leaves M_n such
that its two projections are precisely the polynomial root multisets of
P_{c,n}-u and P_{d,n}-v, including collisions. At each vertex choose the
nearer sign of the second quadratic root and pair the opposite signs.
If both parameter and terminal-target differences are at most δ, every
paired leaf has difference at most E_n, where E_0=δ and
E_{k+1}=sqrt(E_k+δ). This proves fixed-depth convergence with multiplicities
and gives the actual maps between levels; no continuous square-root choice
is assumed.

Uniform attack: at a matched edge a²+c=u, b²+d=v with b the nearer sign,
|a-b| |a| ≤ |u-v|+|c-d|. Thus if all source inverse vertices in a chosen
history satisfy |a|≥R>1, inverse errors admit a bound independent of depth.
One exceptional edge can instead use the square-root bound. Prove a
uniform version by an explicit recursive invariant. This is an estimate
in the original, unrescaled polynomial coordinates; it cannot be silently
transferred to normalized renormalization coordinates.

The next precise construction is a multiplicity-compatible parent projection:
pushing M_{n+1} through (F_c,F_d) gives exactly two copies of M_n. Also,
extend a finite backward history of actual depth n by choosing additional
quadratic preimages. On any parameter disk |c|≤C and terminal disk |w|≤R
with R≥0 and R+C≤R², every vertex stays in the same closed disk |z|≤R.
The closed space of such histories is compact in the product topology.
Consequently a sequence of arbitrarily long actual finite histories and
any already compact first-countable side-state encoding have one
common subsequence with a genuine limiting inverse history and side state.
This last extraction is a classical inverse-limit compactness argument,
but its source map, extension and finite-prefix identities are explicit.
It concerns the ambient unrescaled branch relation, not the marked
renormalization topology.

A further uniform analytic candidate: if each nonterminal source point
of an actual length-n orbit has modulus at least 1, then for every
0<r≤1 the return has a holomorphic right inverse on the entire target
disk B(F_c^n(x),r), taking that disk into B(x,r), with its center sent
to x. Construct it by composing the nearer signed quadratic inverse
at each point, using uniqueness inside B(a,r) and a local logarithm
to prove analyticity. If the orbit starts at zero and the remaining
nonterminal points satisfy the same condition, take the actual source
U={z : z²+c∈g(B(F_c^{n+1}(0),r))}, where g is the tail inverse.
Prove U open, containing zero, and the exact fiber relation
F_c^{n+1}(z)=w in U iff z²+c=g(w), with compact preimages of
compact target subsets. This has exactly the one quadratic branch at
the initial critical point, with a target radius independent of n.
No lower bound on the unrescaled source radius or on the normalized
marking geometry is asserted.

## Evidence

Classical screen: continuity of polynomial root multisets is classical,
e.g. Alexanderian, On continuous dependence of roots of polynomials on
coefficients, Theorems 2.2 and 3.1 (https://aalexan3.math.ncsu.edu/articles/polyroots.pdf).
The construction here is a concrete coherent pairing, not a priority claim
on root continuity. Ordinary complex bounds and Carathéodory compactness
are classical in the setting where their modulus hypotheses hold: Lyubich,
Dynamics of quadratic polynomials I-II (Acta Math. 178 (1997)), §§5, 9 and
Lyubich–Yampolsky, Complex bounds for real maps, Theorem 1.1.
Neither gives the unqualified marked admissibility of H3.

## Dependencies

H3_COERCIVITY; existing actual quadratic polynomial, inverse fiber and
analytic iterate lemmas in the weighted Lean project. No open obligation
is assumed as proved.

## Boundary

A source-faithful decomposition has to additionally establish that the
selected normalized analytic domains and all marked objects (including
relative covers, prime ends, response and Value) are represented in the
same topology and satisfy local extension and nondegeneracy estimates.
ResearchGates.H3 has an uninstantiated compactness predicate; replacing
it by compactness of G_n would not prove the ledger H3. The intended
assembly cannot be claimed solely from the graph theorem. No ledger
change is yet proposed.

## Attribution

The classical results above and the archive's master_transition.md M6,
mlc_closure_proposition.md UPTCR-5, and proved finite-fiber tools.
