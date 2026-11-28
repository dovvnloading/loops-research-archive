---
ledger: NOV26_OPEN_OPTIMAL_LIMIT
result: partial
ai: OpenAI ChatGPT, GPT-6 Astra Pro
human_review: none
---

<a id="parent-wave-exhaustion-20261128"></a>

# Exact limiting parent Wave optimum and geometric convergence

## Claim

The complete, unchanged canonical supremum `SlitWaveLimit.width M univ`
has an explicit value and an attained maximum. For every ordered marking
a < b < c < d, put m=(b-a)/(c-a). With the parameter convention

    K(m) = integral from 0 to pi/2 of 1/sqrt(1-m*sin(theta)^2),

the proved value is

    width M univ = ENNReal.ofReal (K(1-m)/(2*K(m))).

A Borel family of pairwise interior-disjoint, simple, correctly oriented
leaves in the original left relative-homotopy class attains that supremum.
The theorem quantifies over the archive's original complete parent-wave
class and its original all-density Hausdorff-trace modulus.

For the literal limiting quadratic marks a=x_2, b=x_5, c=x_3, d=1,
this evaluates `ActualParentSupremum.limitingParentWidth`. The existing
physical-supremum convergence theorem now has this explicit target.
The parameter sequence is also identified with the unique root in F16's
literal signed kneading chart for every p>=17; no arbitrary IVT choice
or assumed invariant interval remains in that identification.

In addition, there exist C>0 and N>=30 such that every p>=N and every
actual signed tip satisfy

    |physicalParentWidth(p).toReal - limitCoefficient(k)| <= C*(1/sqrt(2))^p.

The constant is independent of p and of the actual signed tip. This
strengthens the archived O(1/p) physical error bound. The canonical fixed-mark
disk exhaustion error is O(1/sqrt(R)), with actual bounded parent-wave
witnesses. The constants and threshold are proved to exist; no effective
numerical values or optimality of the exponent are asserted.

The complete family class is also identified with an independently
defined ideal-slit class: proper simple arcs, the two actual bank ends,
and subordination in every neighborhood of the left base. For the
literal finite disk of radius 2^(-p), every intermediate homotopy stays
in that same disk. Full Borel families and their exact trace moduli
transport in both directions.

The new research endpoint is the exact canonical maximum, its attainment,
and geometric convergence, with the physical and parameter links proved. Previously
archived convergence, estimates, elliptic quadrilateral envelopes, and
classical special-function identities are inputs, not claimed discoveries.

## Evidence

The principal Lean declarations are:

- `ParentWaveExact.parent_width_eq_K`: exact value of the complete original supremum.
- `ParentWaveExact.exists_parentWave_attaining_width`: an actual attaining wave.
- `ActualParentExact.limitingParentWidth_eq_coefficient` and
  `limitingParentWidth_attained`: the literal limiting quadratic objects.
- `ActualParentExact.canonical_physical_parent_optimum_converges_to_explicit`:
  explicit limit of the original physical slit-disk suprema.
- `ActualParentExact.exists_canonical_attained_explicit_parent_limit`:
  constructed model root, positive explicit value, canonical physical sequence,
  and actual maximizing limiting wave.
- `ActualParentNative.physical_parentWave_iff_exists_nativeWave` and
  `physicalNativeWidth_eq_physical`: exact full-family identification on
  the original small physical disk, before importing the limit or rate.
- `ActualParentNative.limiting_nativeWidth_attained` and
  `canonical_native_exponential_error`: the same optimizer and rate for
  the independently defined every-collar ideal waves.
- `ActualParentSelection.signed_chart_root_iff_actual_tip` and
  `exists_unique_signed_chart_root`: equivalence and uniqueness in the
  source's literal equation-free signed chart.

- `ParentWaveExhaustionRate.canonical_parent_inverse_sqrt_exhaustion`: a
  two-sided O(1/sqrt(R)) bound for the complete canonical disk suprema.
- `ActualParentExponential.physical_parent_exponential_error` and
  `canonical_parent_exponential_error`: geometric convergence in the actual
  physical period, uniformly over the named signed family.

### Why the comparison is sharp for the canonical objects

The original relative-homotopy condition forces every competing parent
leaf to meet the left real ray. Splitting there and folding the two pieces
gives an upper bound by half the modulus of all continuous closed-upper-
half-plane crossings. This step permits arbitrary real-axis contacts and
nonrectifiable traces.

The actual quadratic differential is q(z) dz^2, with
q(z)=1/((z-a)(z-b)(z-c)). In the coordinate
t=sqrt(z-a), its primitive has derivative
2/(sqrt(t^2-(b-a))*sqrt(t^2-(c-a))). A derivative-sign argument proves
injectivity on the quadrant. Finite square-root extensions and a proved
uniform limit at infinity give the full rectangle image, its boundary
sides, and a continuous inverse on every row.

Weighted Hausdorff measure transport is proved by local Lipschitz covers
and disjoint measurable decompositions. It applies to all measurable
extended densities and infinite-length traces. Boundary continuations
and removal of the finite branch-point set calibrate all the upper
crossings. The area equality uses the actual conformal Jacobian.

Pulling back the entire continuum of horizontal rows and reflecting it
constructs a canonical Borel parent wave. Its support, endpoint banks,
simplicity, disjoint interiors, and left homotopy class are proved.
Endpoint deletion and reflection preserve the exact trace modulus with
the required factor 1/2. Thus the upper estimate is attained.

The literal rectangle side lengths are evaluated by trigonometric
substitution and the fundamental theorem of calculus. They are
2*K(m)/sqrt(c-a) and 2*K(1-m)/sqrt(c-a), respectively.

### Identification of the complete physical class

The ideal slit completion is defined independently as a closed subset of
C x R by a quadratic equation and a sign constraint. Its open surface
projects homeomorphically to the original slit complement, and its
boundary is a circle with two distinct bank accesses at each interior
slit point. Full physical traces are unchanged by projection.

Continuity at both ideal endpoints and properness are proved, as is
joint continuity of lifted relative homotopies. The every-neighborhood
subordination predicate is equivalent to the original left class. These
statements transport arbitrary Borel wave families, including uncountable
ones, with exactly the same disjoint interiors and trace moduli.

For the literal physical radius 2^(-p), the actual orbit bounds put the
entire ideal base inside the disk. The existing physical within-disk
homotopy theorem then discharges the domain premise. The resulting
`physicalNativeWidth_eq_physical` has no unproved topological bridge as
an assumption. This independent native description is precisely scoped;
its relation to the additional external KKL conventions is recorded in
[SOURCE_BOUNDARY.md](SOURCE_BOUNDARY.md).

### Faster exhaustion of the actual optimizer

Analytic regularity at the inverse quadrant coordinate gives
|F(z)-F(infinity)| <= K/sqrt(|z|) in the literal physical plane, including
its boundary. Every complete inverse horizontal row whose distance from
the infinity corner exceeds K/sqrt(R) lies in the disk of radius R.
The reflected trimmed family is an actual bounded ParentWave, with exact
modulus (J-K/sqrt(R))/(2I). Comparing it with the attained whole-plane
maximum proves the canonical disk estimate.

The proved finite-mark map transports these entire bounded families to
the actual normalized slit disks. Its distortion differs from one by
O(4^(-p)); the available radius is at least 2^p/12. Choosing source radius
2^p/32 and combining the two errors gives C*(1/sqrt(2))^p for the original
physical supremum, using its existing exact conformal dilation.

### The selected physical parameter

`SignedKneadingChart` uses the source's strict 14*4^(-p) and 16*4^(-p)
parameter bounds, return-size bound, literal orbit-product coefficient
tau in (-2,1/4), positive critical prefix, and six signs +--+-+.
For every root in this chart, tau=-kappa and kappa<2 imply the full
invariant physical interval: the exact inverse secant product is bounded
by the endpoint derivative product. The archive's global physical
signed-tip uniqueness then applies. This proves equivalence of the named
chart-root condition and `ActualTip`, not just one inclusion.

### Comparison with the closest archived results

The `marked_wave_supremum_limit_20261127` packet already proves convergence
of these same complete canonical objects, with an O(1/p) error, and
explicitly leaves their exact value and optimizer attainment open.
`H3_WIDTH.md`, section 4.3, gives embedded segment and semidisk lower
competitors and explicitly does not identify them with the full optimum.
The selected radial-width and four-push path-width results concern their
specified circular families. The equality and attained full-class maximum
here are not obtained by renaming any of those selected-family values.

### Validation

The pinned toolchain is Lean 4.32.0. The completed local dependency build

    lake build ActualParentNative ParentWaveSlitCompletion

succeeded with 8,761 build jobs. The repository's full non-draft
`python code/contribute.py check` passes source registration, theorem
indexing, contribution scope, and proof-escape checks. Fresh kernel
queries for the exact value, attainment, geometric rate, and native
physical equality report only `propext`, `Classical.choice`, and
`Quot.sound`.

The exact-value checkpoint 9e88e3ef already passed the complete unchanged
GitHub CI. The unchanged weighted workflow compiles the complete current
project and audits the transitive axioms of every weighted declaration;
the research workflow checks the root and standalone Lean sources as
well. The [PR checks](https://github.com/dovvnloading/loops-research-archive/pull/278/checks)
record the CI verdict for each committed revision. No workflow,
canonical-object definition, ledger entry, or gate status was changed.

## Dependencies

- The open ledger row NOV26_OPEN_OPTIMAL_LIMIT and its F16 source statement.
- `marked_wave_supremum_limit_20261127`: the original full geometric supremum,
  exact physical scaling, convergence, and quantitative error estimate.
- The existing global primitive-window and physical signed-tip uniqueness
  modules, used for the explicit parameter identification.
- `maximal_native_wave_20261123/H3_WIDTH.md`: earlier embedded witnesses and
  full-path upper envelopes, distinguished from the equality proved here.
- Mathlib's complex analysis, interval integration, Hausdorff measure,
  Borel image, and Jacobian theorems.

## Boundary

This is partial progress on the composite ledger row. Exact finite-disk
values W_p*, the comparison with the narrower paired-parent optimum
W_p,2*, and the full parent/child comparison remain outside this theorem.
The ledger equality clause is stale relative to the v2 source, which
records a strict paired-class comparison; no paired equality is asserted.
No ledger or gate status is changed.

The conclusion is exactly the repository's pre-existing ParentWave
supremum and its literal physical quadratic incarnation, now also proved
equal to the independently defined ideal-slit every-collar supremum.
This does not by itself formalize every clause of external KKL A.1:
the hyperbolic ideal-closure identification, the full ten-atom marking,
all short-class exclusions, and global minimal-base conditions are not
proved here. [SOURCE_BOUNDARY.md](SOURCE_BOUNDARY.md) gives the precise
source dictionary and the remaining distinctions. The full composite
external KKL statement is therefore not claimed closed.

The source signed-chart root is now identified for p>=17. No maximal
primitive-component identification or new least-period theorem is claimed.
The decimal diagnostic in ATTACK.md is not a certified numerical enclosure.
MLC and H1-H4 remain open.

## Attribution

Complete elliptic integrals, conformal rectangle coordinates, extremal
length, and the general quadratic-differential method are classical.
Their formulas alone are not the contribution. The result here proves
the missing sharp variational equality and attained optimizer for the
archive's complete canonical objects, with the hypotheses of these
exact-width and rate theorems discharged in Lean and the selected
physical family explicitly linked.
No claim of worldwide priority is inferred from the archive audit.
