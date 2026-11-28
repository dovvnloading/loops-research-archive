# Source boundary audit for the exact parent optimum

This audit records the distinction between the proved Lean objects and the
external KKL wording behind F16. It is an audit of scope, not an additional
mathematical result or a new hypothesis used in the exact-width proof.

## Source locations

The primary definitions are Kahn–Kapiamba–Lyubich,
[arXiv:2606.27272v1, Appendix A.1](https://arxiv.org/html/2606.27272v1#A1.SS1).
The ideal boundary is defined using the universal cover and its deck-group
limit set. Subordination quantifies over every neighborhood and fixes
ideal endpoints. Marked paths exclude subordination to any multi-interval
of at most two atoms. The base and two ends are smallest multi-intervals;
the crest is the base minus the two ends.

The repository specializes these definitions in:

- `research/independent_audits/real_primitive_tip_family_canonical_width_20261116/NOTE.md`, §1;
- `research/independent_audits/marked_slit_path_bridge_20261123/IDEAL_BOUNDARY.md`, §§2–4;
- `research/independent_audits/marked_slit_path_bridge_20261123/WIDTH_TRANSFER.md`, §§1–2 and §6;
- `research/independent_audits/maximal_native_wave_20261123/H3_WIDTH.md`, Lemma 3.1 and §4.3;
- `research/tip_family_theorem/THEOREM.md`, Open problem 2.

The written ideal-boundary proof invokes annular uniformization and
boundary extension to identify the slit-access model with KKL's boundary.
That written proof is not, by itself, a Lean theorem in this project.

## Exact dictionary for the selected parent

Before positive affine normalization, the four physical marking entries are

| Lean marking | Actual orbit cut |
|---|---|
| `M.left` | `x_(2p)` |
| `M.first` | `x_(5p)` |
| `M.second` | `x_(3p)` |
| `M.right` | `x_p` |

The selected physical domain is the actual disk with that slit removed.
Its prescribed end atoms are the two distinct bank accesses to
`(M.first,M.second)`. In the source's cyclic numbering they are
`I9` below and `I1` above. The intervening atom `I0` passes through
the left tip.

In the algebraic completion constructed in
`ParentWaveIdealBanks.lean`, the source's proposed three-atom base has
the following concrete candidate:

`leftBase M = {p ∈ completion M | p.1.im = 0 ∧ M.left ≤ p.1.re ∧ p.1.re < M.second}`.

The candidate open middle atom uses `p.1.re < M.first` instead.
Removing the two open ending atoms from the base leaves the middle
atom and its two bank junctions, corresponding to the closed inequality
`p.1.re ≤ M.first`. Thus the intended crest is the closed middle
atom, not only its open interior. These are the relevant actual bank
sets; no Euclidean landing point identifies the two bank accesses.

## What the new Lean native modules do prove

The completion is an independently defined closed subset of
`ℂ × ℝ`, with the extra coordinate satisfying an explicit quadratic
equation and a sign constraint. It is not defined to mean
`ParentLeaf` or `LeftClass`.

`ParentWaveSlitCompletion.openSurfaceHomeomorph` identifies its open
part with the literal physical slit complement. The same module proves
the ellipse description of the boundary and a homeomorphism with a
single circle. These are genuine topological statements about the
constructed completion.

`IdealArc` requires continuity on the full parameter interval, actual
lower and upper ideal endpoints, interior avoidance of the slit, and
interior simplicity. Projection and lifting preserve the literal full
physical traces and interior traces.

`ParentWaveIdealHomotopy` proves both directions between relative
homotopy in this completion and the archive's original physical relative
homotopy. Uniform endpoint-bank collars are proved from continuity; they
are not added assumptions. `ParentWaveIdealHomotopyIn` preserves the
specified outer domain at every intermediate point.

`ParentWaveNativeClass` proves that every-neighborhood subordination
to the actual `leftBase` is equivalent to the original `LeftClass`.
The representatives exist in every open ambient neighborhood of that
base. The converse excludes the right ray and constructs the required
physical homotopy. `ParentWaveNativeClassIn` gives the corresponding
finite-disk equivalence in open convex domains once the literal physical
within-domain class is supplied. `ActualParentNative` discharges this
condition for the original disk of radius `2^(-p)` at every p>=17,
using the actual orbit bounds and the archived physical-disk homotopy
theorem.

`ParentWaveNativeWave` and `ParentWaveNativeWaveIn` transport entire
Borel families in both directions, including arbitrary uncountable
families, disjoint interiors, and exact physical trace sets. Their width
equalities therefore identify the independently defined native suprema
with the original `SlitWaveLimit.width` suprema, in the plane and in
the literal original physical disks. `physicalNativeWidth_eq_physical`
proves the latter equality before the exact limit and rate are transferred. There is no countable-subfamily or selected
witness substitution in those equality statements.

## What is not yet a Lean identification with every clause of A.1

1. **The external compactification.** A homeomorphism of open surfaces
   and a separate homeomorphism of boundary circles do not establish
   that the identity extends to a homeomorphism with the particular
   hyperbolic ideal closure defined by KKL. The required joint
   identification with `(∂D \\ Λ)/Δ`, or an equivalent proved
   prime-end/annular collar construction, is not supplied by those
   separate homeomorphisms. The finite surface also has an outer ideal
   circle; the inner algebraic completion alone does not construct it.

2. **The complete original marking.** The native predicates name the
   two ending atoms and the left base directly. They do not define the
   full original ten-atom cyclic marking, its marking junctions, and
   all its connected multi-intervals. The source's other cuts include
   `x_(6p)`, the dividing fixed point, and `x_(4p)`.

3. **All short classes and global minimality.** The selected
   every-collar predicate is not itself the universally quantified
   exclusion for every multi-interval of at most two atoms. Nor is
   minimality among subintervals of the chosen base the same as
   being the smallest base among every cyclic multi-interval. A long
   interval can traverse the other side of the boundary, and can
   contain all three open atoms while omitting an intervening
   junction. The relative class must be checked at those cuts as
   well. End-atom labels alone do not perform this check.

4. **The native supremum's precise class.** The Lean native waves have
   Borel support and prescribed lower-to-upper parametrization. Their
   exact equality with the archive's original Borel parent-wave
   supremum is proved. A literal identification with every source
   formulation of “lamination” must state the same measurability and
   parametrization conventions, or prove the harmless passage between
   them. Empty families, allowed by the Lean predicates, also have no
   prescribed nonempty minimal base; they contribute width zero and
   do not affect the positive attained supremum.

The existing left-crossing theorem can exclude subordination to a
boundary set lying entirely to the right of the left tip, by choosing
the open neighborhood with the same strict coordinate inequality.
That is useful but does not establish all the missing cyclic-cut
claims above.

## Consequence for F16 and the claim boundary

The exact value, attainment, and geometric physical convergence are
unconditional Lean results for the archive's original complete parent
suprema. The newly proved native equivalences give a substantial
independent topological description of those same canonical objects.
They should be stated that way. The external KKL hyperbolic-boundary
identification and the full marking/minimal-base package should not
be described as compiled theorems.

The ledger row also contains an older question about equality with the
paired-parent optimum. The current
`research/tip_family_theorem/THEOREM.md`, Open problem 2, instead
records the strict comparison `W_(p,2)* ≤ C_p/2 < W_p*` under its
written source hypotheses. The present work neither proves equality
of those classes nor supplies a new complete Lean proof of that
separate comparison. The composite ledger row must remain partial.

Finally, the whole-plane slit limit has a cusp at infinity. The written
`WIDTH_TRANSFER.md`, §6, already explains why infinity must not be
called an outer ideal-circle atom in KKL's cusp-free category. The
limiting canonical optimization is correctly stated as a plane-slit
optimization; the actual finite disks remain distinct objects.

