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



### Candidate for the normalized marked-return decomposition (recorded before new Lean code)

The source of H3 is Definition 4.1 of regime_and_hulls.md and UPTCR-5 of
mlc_closure_proposition.md. In particular the checkpoint surfaces may be
ql, psi-ql, sectorial, or puzzle-marked; the topology is required to be
specified but is not a defined common Lean topology. ResearchGates.H3
deliberately leaves the analytic compactness predicate uninstantiated.

For a *declared* affine normalized disk restriction of an actual selected
quadratic return, keep the physical parameter c, positive return depth n,
source origin x, nonzero source scale a and target scale b, actual source
domain U, and local degree d in {1,2}. Its return is the actual polynomial
P(z)=(F_c^n(x+a z)-F_c^n(x))/b. Its power-coordinate inverse h on the
closed unit disk must satisfy h(0)=0 and, for w in the open unit disk,
(z in U and P(z)=w) iff z^d=h(w), and P(U) is contained in the disk.
This is a restriction identity on the prescribed U, not a newly chosen
germ or substitution of an arbitrary branch graph. Chart coordinates
are supplied by the source, not optimized after seeing a sequence.

Proposed H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY (disk-chart portion):
for each fixed bound on the actual potential and normalized side
constraints, every declared chart label k has constants 0<m_k<=M_k,
independent of the checkpoint and return depth, and admits such an h
analytic on the disk, with
  m_k |u-v| <= |h(u)-h(v)| <= M_k |u-v|
for u,v in the closed normalized disk. The local degree is fixed by the
label, and proof-used interior graph marks are carried by the actual
restriction, not selected again in the limit. This is a quantitative
sufficient hypothesis, not a claim that H3 necessarily gives this
particular strong disk certificate.

Proposed theorem: from these explicit estimates and the existing
actual ambient-history/side-state compactness, extract a *single*
subsequence on which every countably labeled chart converges uniformly
on its closed normalized disk to an analytic injective power-coordinate
inverse, with the lower bound retained. The limiting map is obtained
by inverting h on its open image and composing with z^d. Construct
its open source and prove exact fibers and compact preimages of
compact target sets; retained interior graph marks satisfy the limiting
equation. This is an actual nondegenerate limit of the selected
normalized graphs, even when n tends to infinity. Classical ingredients:
Arzela-Ascoli, the Weierstrass theorem on holomorphic limits, and the
open mapping theorem (not a priority claim on these theorems).

A separate part is named H3_MARKED_ATLAS_AND_OBSERVABLE_REALIZATION:
the source has to supply the countable chart atlas of *all* proof-used
actual marked domains in its prescribed normalization (including
nonplanar/virtual charts), with compatibility on overlaps and on the
relative-cover and ideal-end relations; it must identify the response
forms and Value features of the realized limiting charts with the
limits of the declared normalized observables. This includes a
source-faithful reconstruction of the full carrier, not just its
local polynomial graph. It is not included in the disk estimate,
and it is not proved by the symbolic compactification. No arbitrary
admissibility predicate will be set equal to the H3 conclusion.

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

### Normalized-return and marked-assembly decomposition

- `H3NormalizedReturnAtlas.lean`: `SelectedReturn.realizes` identifies the
  entire prescribed normalized source restriction of the actual iterate
  with an exact inverse power-coordinate graph. The quantitative condition
  `H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY` is uniform in checkpoints
  for each fixed bound and label. `normalized_graph_compactness_of_uniform`
  and `joint_normalized_atlas_limit` extract analytic injective inverse
  charts on one subsequence, with their lower and upper distance estimates,
  alongside actual ambient inverse histories, side-state convergence and
  the fixed-depth root matches. `marked_graph_incidence_limit` preserves
  the marked graph equations.
- `H3NormalizedReturnReconstruction.lean`: `disk_deriv_lower`,
  `disk_analytic_inverse`, `power_return_reconstruction`,
  `selected_source_eq_power`, `selected_map_eq_power`, and
  `normalized_graph_limits_are_proper`. Construct the limiting open source,
  holomorphic proper map and exact degree-one or degree-two fiber relation
  from the limiting inverse chart itself. At each finite checkpoint the
  selected physical source and map are exactly those reconstructed from
  the chart. No normality or nondegeneracy conclusion is assumed.
- `H3SourceMarkedDecomposition.lean`: `H3_COERCIVITY` is the sequential
  admissible, nondegenerate full-marked-record compactness proposition at
  a fixed source presentation. Its record has all seven slots of the
  source, not just graph coordinates. The theorem
  `H3_COERCIVITY_of_uniform_and_realization` combines the preceding
  analytic limit construction with two named hypotheses:
  `H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY` and
  `H3_MARKED_ATLAS_AND_OBSERVABLE_REALIZATION`. The second concerns the
  source's fixed overlap, cover, end and observable relations, exact
  finite-checkpoint readout, continuity of reconstruction on the
  compatibility locus, and local recognition from proper charts. It
  contains no subsequence or compactness predicate for the full marked record.

All six modules are registered in the existing weighted build and bridge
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

The two-part implication is at a fixed source interface. It is not an
unconditional proof of H3, and is not yet an instantiated decomposition
of the complete physical ledger proposition. Definition 4.1 and UPTCR-5
do not furnish a common Lean type and topology for all ql, psi-ql,
sectorial and puzzle-marked checkpoints. This prevents replacing the
source parameters with an arbitrary instance and calling it the actual
ledger statement.

**H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY** is the quantitative analytic
part: for the actual selected normalized restrictions, prove the stated
positive lower and finite upper power-inverse distance estimates from the
source's bounded potential, incidence and congestion, independently of
return depth. The exact source and normalization are fixed beforehand.
The theorem is a sufficient quantitative certificate, not a proved
necessary characterization of H3.

**H3_MARKED_ATLAS_AND_OBSERVABLE_REALIZATION** is the distinct remaining
source clause. Supply the actual full marked types/topologies and a
source-faithful chart presentation, verify the genuine overlap/relative
cover/protected-end relations and continuity of response and Value
readout, and verify local admissible nondegenerate recognition of the
reconstructed record from the proper analytic charts and compatible
data. Neither a symbolic compactification nor a bare polynomial inverse
history gives this identification. The Lean statement exposes rather
than discharges the recognition requirement. Compactness of the full
record is not one of its hypotheses.

Recommended ledger action: record the proved normalized-return analytic
assembly and the conditional two-part implication, with the two named
open parts above as a proposed source-interface decomposition. Do not
promote H3_COERCIVITY or delete its existing dependencies; accepting the
decomposition as a decomposition of the *actual* ledger statement still
requires the physical source realization and identification. No ledger
file has been changed. The separate stacked PR #309 attacks the first
part by an actual derivative-normalized finite orbit budget.

## Attribution

The classical results above and the archive's master_transition.md M6,
mlc_closure_proposition.md UPTCR-5, and proved finite-fiber tools.
