---
ledger: H3_COERCIVITY
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h3-inverse-graph-assembly-20261129"></a>

# Finite-depth inverse graphs and uniform inverse-branch estimates

## Claim

The initial candidate was recorded before formalization in commits 546465d and 5033fa1. Put F_c(z)=z²+c, P_{c,n}=F_c^n, and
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

A further uniform analytic subcase: if each nonterminal source point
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
compact target subsets. The fiber equation has two distinct roots off the center and one at the center,
with a target radius independent of n.
No lower bound on the unrescaled source radius or on the normalized
marking geometry is asserted.

## Evidence

### Lean construction and assembly

- `formalization/weighted/QuadraticInverseGraphMatching.lean`: `graphParam_range`,
  `graphParam_contDiff`, `inverseGraph_closed`, `graphParent_image`,
  `pairedLeaves_factor_left`, `pairedLeaves_factor_right`, `pairedLeaves_roots_left`,
  `pairedLeaves_roots_right`, `pairedLeaves_card`, `fixed_depth_multiset_matching`.
  These identify genuine polynomial roots with multiplicities; the multiset is
  built recursively, and the factorization uses (X-a)(X+a)=X²-a².
- `formalization/weighted/QuadraticInverseHistoryCompactness.lean`:
  `pairedLeaves_parent`, `extendHistory_prefix`, `extendHistory_step`,
  `boundedHistories_compact`, `joint_history_limit`, `eventually_actual_prefix`,
  `pairedLeaves_eventually_close`, `joint_branch_graph_assembly`. The assembly
  theorem uses one strictly increasing subsequence for the parameter, full
  actual inverse history, compact first-countable side state, and convergence
  of the coherent root matching at every fixed level. The parent identity
  retains the two occurrences of every inverse vertex. Compactness follows
  from the closed relations in the countable product of the common disks;
  the finite-prefix identity ensures that any fixed level is eventually part
  of the original return if depths diverge.
- `LoopsQuadraticInverseGraphMatching.bounded_exception_shadowing`: for every R>1, m and epsilon>0,
  there is delta>0 independent of return depth. For two actual quadratic
  parameters within delta and terminal values within delta, if at most m
  of the original source vertices have norm less than R, the perturbed
  terminal value has a genuine inverse point within epsilon of the original
  starting point. Put E >= delta/(R-1), E >= delta; at a separated edge the
  error remains <= E, and each exceptional edge replaces E by
  max(E,sqrt(E+delta)). The resulting continuous finite-budget function
  tends to zero at delta=0, irrespective of total depth.
- `formalization/weighted/QuadraticUniformInverseDisks.lean`:
  `nearRoot_analyticOn`, `returnInverse_disk`, `uniform_critical_return_graph`.
  These construct holomorphic inverse maps on the fixed target disk, not
  just inverse points. Uniqueness of the closer root in the open source
  disk makes the local logarithmic branches agree; composition gives the
  actual inverse iterate. For the initial critical step the source is the
  full quadratic preimage of the image of the tail inverse. The open mapping
  theorem gives openness, the fiber equation gives exact inverse images,
  and properness of the quadratic gives compact inverse images of compact
  target subsets. No connectedness or normalized lower source-radius bound
  is asserted.

All three modules are registered in the existing weighted build and bridge
index. No additional axioms or open ledger obligation are invoked. The
GitHub Actions build and contribution intake are the validation path here;
no local Lean toolchain was available.

### Classical screen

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
it by compactness of G_n would not prove the ledger H3. The theorem `joint_branch_graph_assembly` is an actual ambient-graph
assembly theorem, not a Lean implication to the entire ledger statement.

Name the remaining source-realization problem **H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY**
(proposed research label only, not a ledger row). A concrete analytic subproblem
is to obtain, for actual selected returns of unbounded depth and in the
source-prescribed normalized coordinates, uniformly positive target radii
and nondegenerate holomorphic inverse charts on those disks, including the
initial quadratic critical step, or the appropriate source-defined replacement
at virtual checkpoints. The source's potential, incidence and congestion
bounds have not been shown to imply either the separated-orbit or bounded-
exception hypotheses above. Even an unrescaled fixed target disk does not
control the normalized source size. In addition the local analytic charts
must assemble the actual carriers, relative covers, marked prime ends,
response forms and Value features, with the correct transition and convergence
relations. The global inverse graph alone does not encode those objects.

This names the precise outstanding source-realization issue without claiming
that it is a single strictly smaller sufficient hypothesis. A qualifying
proved decomposition of full H3 is still missing. Recommended ledger action:
record the proved ambient inverse-graph/side-state compactness lemma and the
conditional uniform inverse-disk construction as partial evidence under H3;
leave H3_COERCIVITY open and its dependency list unchanged. No ledger edit,
closure, or new proved dependency is justified by this contribution.

## Attribution

The classical results above and the archive's master_transition.md M6,
mlc_closure_proposition.md UPTCR-5, and proved finite-fiber tools.
