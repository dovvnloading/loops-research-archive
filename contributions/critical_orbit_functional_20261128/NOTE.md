---
ledger: UNIVERSAL_PROTECTED_TOWER_CLOSURE
result: partial
ai: OpenAI ChatGPT GPT-6
human_review: none
---

<a id="critical-orbit-functional-20261128"></a>

# Unlabelled critical omega-limit sets separate quadratic parameters

**Kernel-validated conditional actual-family theorem.** The complete weighted
Lean 4.32.0 / mathlib build and strict transitive axiom audit passed on
proof revision `8e18d48351cbe62e279ecfa2de72ab79043fc193` in
[weighted CI run 46150812936](https://github.com/dovvnloading/loops-research-archive/actions/runs/46150812936).
Both new modules compiled, and the audit reported allowed axioms only
(`propext`, `Classical.choice`, `Quot.sound`) across 373 modules
and 9,309 declarations. The proof includes the implication to actual
pointwise Mandelbrot local connectivity, not merely an isolated invariant
set assertion.
An earlier finite sign-wall proposal was rejected (closed PR #283);
a new draft was opened before the theorem source was added:
[PR #284](https://github.com/dovvnloading/loops-research-archive/pull/284).
The pre-formalization statement and classical pre-check are preserved in
[CANDIDATE.md](CANDIDATE.md).

## Claim

Let `f_c(z)=z²+c` and `P_n(c)=f_c^n(0)`. The *actual* bounded
critical-orbit locus is
`M={c∈ℂ:∃ B∈ℝ,∀ n, |P_n(c)|≤B}`.
For every `c∈M` define the **unlabelled recurrent critical footprint**
`Ω(c)={z∈ℂ: z is a subsequential limit of P_n(c) along indices tending to ∞}`.

**Quadratic fingerprint theorem:** For every `c,d∈M`,
`Ω(c)=Ω(d)` implies `c=d`. The invariants are *sets*, not
parametrized or matched critical orbits; no conjugacy or orbit-difference
identity is assumed.

**Pointwise MLC criterion:** Suppose `q:M→Y` is a continuous surjection
onto a Hausdorff locally connected space with connected point fibers.
If `Ω(d)=Ω(c)` for **every** `d` in the fiber `q⁻¹(q(c))`, then
`q⁻¹(q(c))={c}`. Moreover, every neighborhood of `c` in the actual
Mandelbrot set contains an open connected neighborhood of `c`.

A weaker, asymmetric **common-core test** also suffices: each fiber pair
`(c,d)` has a nonempty compact set `K=K_{c,d}⊆ℂ` for which
`f_c(K)=K` and `f_d(K)⊆K`. No label preservation is required.
The omega-fingerprint criterion proves this test by taking `K=Ω(c)`.

**Sharpened one-sided criterion (retained):** The base parameter's
actual recurrent footprint `Ω(c)` alone suffices. Suppose
`f_d(Ω(c))⊆Ω(c)` for each `d∈q⁻¹(q(c))`; no equality of
two omega-limit sets is required. Then the fiber is a singleton and
the actual Mandelbrot set has a connected-open neighborhood basis at `c`.
Equivalently, if `d≠c`, then **there exists an actual recurrent point**
`z∈Ω(c)` such that `z²+d∉Ω(c)`. This one-sided exit is an
explicit obstruction in the *dynamical plane of the base quadratic*
rather than a trajectory identity between parameters.

## Evidence

### Mathematical argument

1. **Actual omega-limit sets are nonempty and compact.** Boundedness
   of `P_n(c)` gives a compact closed disk containing the orbit.
   A convergent subsequence provides a cluster point. The full set of
   such subsequential limits is closed (the cluster-point set of the
   pushforward of `atTop`) and lies in the disk.

2. **Crucial ONTO invariance, not merely forward invariance.**
   If `z` is a subsequential limit along `n_k→∞`, continuity gives
   `f_c(z)∈Ω(c)`. Conversely, consider the predecessor values
   `P_{n_k-1}(c)`. They remain in the same compact disk, so along a
   sub-subsequence they converge to some `w∈Ω(c)`. Continuity
   gives `f_c(w)=z`. Hence `f_c(Ω(c))=Ω(c)`.

3. **The compact-translation obstruction.** Suppose nonempty compact
   `K` satisfies `f_c(K)=K` and `f_d(K)⊆K`. Every `z∈K`
   has a preimage `w∈K` under `f_c`. Then
   `f_d(w)=f_c(w)+(d-c)=z+(d-c)∈K`. Therefore
   `K+(d-c)⊆K`. If `t=d-c≠0`, the continuous height
   `h(z)=Re(z/t)` attains a maximum on `K`, while
   `h(z+t)=h(z)+1`, a contradiction. Thus `c=d`.
   This compares the common invariant **set**, not two critical-orbit
   trajectories; no telescoping, transport, cohomological, susceptibility,
   analytic metric, or orbit-secant identity is used.

4. **Full actual-family rigidity.** If `Ω(c)=Ω(d)`, choose
   `K=Ω(c)` in Step 3. Step 2 supplies `f_c(K)=K`
   and `f_d(K)=K`. Thus `c=d`.

5. **Stronger one-sided recurrent exit.** The same Step 3 with
   `K=Ω(c)` proves that whenever `c≠d`, `f_d` must send
   *some* point of `Ω(c)` outside `Ω(c)`: otherwise every element
   would be mapped into `K` and Step 3 would give `c=d`. This is
   a genuine actual-family obstruction and does not require computing
   the critical orbit of `d` at all.

6. **MLC endpoint.** The archive's `QuadraticEscape` proves that
   `M` is closed. Its second-iterate escape estimate gives
   `|c|≤3` for `c∈M`, so `M` is compact. Each fiber point
   has the same footprint as `c`, hence Step 4 proves the fiber is
   exactly `{c}`. The existing classical closed-monotone quotient
   theorem then constructs the open connected neighborhoods.

### Formalized statements

[QuadraticRecurrentFingerprint.lean](../../formalization/weighted/QuadraticRecurrentFingerprint.lean):
- `parameter_eq_of_common_core`
- `parameter_eq_of_hasCommonCore`
- `mandelbrot_isClosed`
- `mandelbrot_norm_le_three`
- `mandelbrot_isCompact`
- `fiber_singleton_of_common_core`
- `locallyConnectedAt_of_common_core`

[QuadraticRecurrentOmega.lean](../../formalization/weighted/QuadraticRecurrentOmega.lean):
- `criticalOmega_isClosed`, `criticalOmega_nonempty`,
  `criticalOmega_isCompact`
- `criticalOmega_forward`, `criticalOmega_predecessor`,
  `criticalOmega_image_eq`
- `parameter_eq_of_equal_criticalOmega`
- `fiber_singleton_of_same_omega`
- **`locallyConnectedAt_of_same_omega`** (first actual MLC-relevant endpoint)
- `exists_omega_exit_of_distinct` (a recurrent point escapes the base footprint)
- `fiber_singleton_of_preserved_omega`
- **`locallyConnectedAt_of_preserved_omega`** (stronger one-sided MLC endpoint)

Both modules are registered in the weighted Lake default targets,
the physical bridge theorem index, and the source ledger.
**CI validation:** both modules passed the full weighted Lake build
at revision `8e18d48351cbe62e279ecfa2de72ab79043fc193`.
The [weighted run](https://github.com/dovvnloading/loops-research-archive/actions/runs/46150812936)
reported `AXIOM_AUDIT weighted QuadraticRecurrentFingerprint:
13 declarations, 9 theorems; allowed axioms only` and
`AXIOM_AUDIT weighted QuadraticRecurrentOmega:
27 declarations, 24 theorems; allowed axioms only`,
ending with `AXIOM_AUDIT_PASS weighted: 373 modules, 9309 declarations`.
The coverage check (forbidden proof trust escapes and registration),
Contribution intake and model-to-geometry coverage passed on this revision.
The preceding run exposed one simplification error in
`criticalOmega_isCompact`, corrected by including `Function.comp_apply`;
no statements, assumptions, or theorems were weakened.

## Dependencies

The standing archive hypothesis is
`UNIVERSAL_PROTECTED_TOWER_CLOSURE`, the six-clause Universal
Protected-Tower Compactness and Rigidity Proposition for every infinitely
renormalizable quadratic. The recorded `UPTCR_IMPLIES_MLC` implication
remains conditional on it. Our theorem gives an **independent,
conditional** criterion and does not discharge the UPTCR gate.

The only imported analytic result used by the new modules is the
archive's existing verified `QuadraticEscape` compactness support;
the closed-monotone quotient implication is the classical topology
already proved in `QuadraticMonotoneFiberTopology`.

Closest classical results screened *before* formalization:
J. Milnor and W. Thurston, *On Iterated Maps of the Interval*, §13
(real kneading monotonicity); D. Schleicher, *On Fibers and Local
Connectivity of Mandelbrot and Multibrot Sets* (1999),
https://arxiv.org/abs/math/9902155 (trivial fiber and local
connectivity); F. Pakovich, *On polynomials sharing preimages of compact
sets and related questions*, GAFA 18 (2008),
https://arxiv.org/abs/math/0603452 (completely invariant compact
sets, unlike the generally non-backward-invariant critical omega set).
These do not directly state the unlabelled critical-omega fingerprint
theorem. The compact translation argument and omega-limit properties
are elementary classical supporting results; no universal literature
priority is asserted. See [CANDIDATE.md](CANDIDATE.md).

## Boundary

**MLC remains open.** The new criteria are conditional on the
**additional** statement that each fiber parameter at least forward-preserves
the base recurrent footprint (or, for the first criterion, has identical
critical omega-limit set); it does not
establish that for a canonical Mandelbrot combinatorial quotient or any
previously unresolved infinitely renormalizable parameter. It does not
construct or identify the abstract pinched-disk quotient and gives no
uniform tower realization. The common compact-core obstruction by itself
is elementary; the claim's genuinely quadratic content is the
nonlabelled critical omega-limit formulation **with an explicit MLC
implication**. Every future change to the Lean source requires a new strict CI pass.
No ledger status changes.

## Attribution

Fatou, Julia, Douady, Hubbard, Yoccoz, Thurston and Sullivan provided
the historical framework for quadratic complex dynamics. The archive's
existing `QuadraticEscape` and `QuadraticMonotoneFiberTopology`
supply supporting formal results. The proposed criterion, candidate
screen, Lean development, and this research note were authored by
OpenAI ChatGPT GPT-6 without human review.
