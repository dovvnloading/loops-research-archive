---
ledger: UNIVERSAL_PROTECTED_TOWER_CLOSURE
result: partial
status: theorem-submitted-kernel-validation-in-progress
ai: OpenAI ChatGPT GPT-6
human_review: none
---

<a id="postcritical-cohomology-20261128"></a>

# Nonlinear postcritical cohomology: a finite phase-reversal obstruction and a conditional pointwise MLC theorem

**Scope:** This is an actual-quadratic conditional reduction with a finite-time
necessary obstruction. It is **not** a proof of MLC, the six clauses of UPTCR,
or a new parameter class at which M is locally connected. The source and
theorem registration are committed to this PR. The actual Lean build/axiom
verdict is determined by the linked GitHub Actions checks; a submitted source
file by itself is not a certified theorem. In particular, the first weighted
run located an algebraic normalization mistake in `normalized_step`; the
correction was pushed to this PR and requires a new successful run.

## Claim

Let `f_c(z)=z²+c`, `P_0(c)=0`, and `P_(n+1)(c)=P_n(c)²+c`.
Define the **actual Mandelbrot parameter locus**
\[
M=\{c\in\mathbb C:\sup_n|P_n(c)|<\infty\}.
\]
Write `X_n(c)=P_(n+1)(c)` and define the **one-base-orbit spatial cocycle**
\[
D_0(c)=1,\qquad D_{n+1}(c)=2X_n(c)D_n(c).
\]
The central finite nonlinear correction at a pair `c,d` is
\[
h=d-c,\qquad
\Delta_n=X_n(d)-X_n(c),\qquad
K_n(c,d)=\frac{h+\Delta_n^2}{D_{n+1}(c)}.
\]

### Theorem A — inevitable finite negative cohomological phase

Suppose `c,d∈M`, `d≠c`,
`X_n(c)≠0` for every `n`, and
`D_n(c)⁻¹→0` as a complex sequence. Then **there is a finite integer n**
such that
\[
\operatorname{Re}\left(
\frac{h+\Delta_n(c,d)^2}{hD_{n+1}(c)}
\right)<0. \tag{A}
\]
The condition is a genuine dynamical derivative-growth hypothesis for the
single map `f_c`, not a metric estimate on two orbits. The conclusion is a
sign change of an **exact finite nonlinear residual**. No termwise or
uniform convergence of a mixed susceptibility series occurs.

The Lean theorem implementing (A) is
`QuadraticCohomologicalCone.exists_negative_cohomological_phase`.

### Theorem B — the half-plane obstruction implies triviality of a fiber

Let `q:M→Y` be a **specified** continuous monotone surjection onto a
locally connected Hausdorff space; thus its point fibers are connected.
Fix `c∈M` satisfying the same nonvanishing and derivative-growth hypotheses.
Suppose the **no-negative-correction barrier** holds on its fiber:
\[
\forall d\in q^{-1}(q(c)),\ \forall n\ge0,\qquad
\operatorname{Re}\left(
(d-c)^{-1}K_n(c,d)
\right)\ge0.\tag{B}
\]
At `d=c`, the inverse is interpreted as zero, exactly as in Lean, so
this part is automatic. Then
\[
q^{-1}(q(c))=\{c\}.
\]
Moreover the **genuine Mandelbrot set** `M` has a relative open connected
neighborhood basis at `c`:
\[
\forall U\in\mathcal N_M(c)\ \exists V\subset U:
\quad c\in V,\quad V\ \text{open and connected in }M.\tag{C}
\]
The corresponding Lean declarations are
`fiber_eq_singleton_of_halfPlane` and
`locallyConnectedAt_of_halfPlane`, with conclusion (C) explicitly present
in the latter theorem's type.

## Evidence

### Exact mathematical derivation

The actual two-parameter recurrence gives
\[
\Delta_{n+1}
=2X_n(c)\Delta_n+(d-c)+\Delta_n^2. \tag{1}
\]
This is not a first-order approximation: it retains the complete quadratic
nonlinearity. Because `X_n(c)≠0` implies `D_n(c)≠0`, division of (1) by
`D_{n+1}` yields the **exact cohomological identity**
\[
E_{n+1}=E_n+K_n,\qquad
E_n=\frac{\Delta_n}{D_n},\quad
E_0=d-c. \tag{2}
\]
Assume every correction in (A) has nonnegative real projection.
Inducting (2) then gives
\[
1\le \operatorname{Re}\left(\frac{E_N}{d-c}\right)
\le\frac{\lvert \Delta_N\rvert}{\lvert d-c\rvert}
\lvert D_N^{-1}\rvert\qquad\text{for all }N.\tag{3}
\]
Since `c,d∈M`, there are bounds `B_c,B_d` with
`|Δ_N|≤B_c+B_d` for every N. The right hand side of (3)
converges to zero under the explicit one-map hypothesis
`D_N⁻¹→0`. This contradicts the left hand side. Thus at least one
finite normalized correction is strictly in the **negative** half-plane.
There is no passage along a differentiable path in a fiber.

Under (B), any `d≠c` in the designated fiber contradicts Theorem A.
Thus that fiber is a singleton. For the final MLC-facing claim, the actual
quadratic parameter set is compact: its equality with the zero locus of the
proved continuous parameter escape function gives closedness, and the
existing quadratic escape bound at the second iterate gives the coarse
uniform bound `|c|≤3`. This uses the escape function **for compactness
only**, never a Green-potential density criterion.

A continuous map from that compact parameter set to Hausdorff `Y` is
closed. The classical closed-monotone-quotient argument pulls back a
connected open neighborhood of `q(c)` that excludes the image of the
closed complement of an arbitrary neighborhood of `c`; the singleton
fiber makes this possible. The inverse image is open, connected, contains
`c`, and lies in the original neighborhood. In Lean the ordinary
supporting topology is the already proved
`LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber`,
with no claim of novelty for the topology itself.

The no-negative condition in Theorem B is a **strong sufficient hypothesis**,
not something proved for the canonical Mandelbrot combinatorial fibers.
Theorem A by contrast is unconditional for **every** pair satisfying
its explicit bounded-orbit and derivative-growth assumptions. A direct
illustration is `c=-2, d=-1`: both critical orbits are bounded,
`D_1(-2)=-4`, `Δ_0=1`, and the normalized `n=0` correction is
`-1/2`. This illustration is not offered as a new MLC case.

### Pre-formalization novelty check

The exact candidate and its closest classical comparisons were **committed
before the Lean source** in [CANDIDATE.md](CANDIDATE.md). In particular:
- Tsujii's positive transversality in a real Collet–Eckmann regime concerns
  infinitesimal parameter/spatial derivative ratios, not the finite
  nonlinear complex pair obstruction (A).
- Levin–Shen–van Strien's finite critical relation transversality is a
  nearby classical antecedent, not a proved fiber phase-reversal theorem.
- Rivera-Letelier's summability/geometry results already cover some
  derivative-summability regimes; no absolute sum is assumed here.
- Schleicher's fiber-local-connectivity implication is supporting classical
  topology, not the proposed dynamical contribution.
- The archive's mixed-susceptibility module uses a product built from
  `P_j(c)+P_j(d)` and uniform convergence of an infinite two-orbit
  series. The present cocycle depends only on `c`, and the conclusion is
  forced by finite signs without susceptibility-series convergence.
- The previous closed PR #280 used a uniform metric assumption on orbit
  displacement; Theorem A has no such premise.

No identical theorem or direct classical implication was found in that
**bounded** source check. This is **not** a certification of worldwide
literature priority. The quadratic recurrence and variation-of-constants
identity are elementary; the proposed new contribution is the universal
finite negative-phase conclusion (A) and the conditional true-M endpoint.

### Lean proof and exact theorem list

The new registered file
[QuadraticCohomologicalCone.lean](../../formalization/weighted/QuadraticCohomologicalCone.lean)
imports `QuadraticEscape` and `QuadraticMonotoneFiberTopology` but no
mixed-susceptibility theory. It has eleven public theorem names:

`derivativeCocycle_ne_zero`,
`displacement_succ`,
`normalized_step`,
`normalized_re_ge_one`,
`exists_negative_cohomological_phase`,
`mandelbrot_eq_zero_escape`,
`mandelbrot_isClosed`,
`mandelbrot_norm_le_three`,
`mandelbrot_isCompact`,
`fiber_eq_singleton_of_halfPlane`,
`locallyConnectedAt_of_halfPlane`.

The existing build target, physical bridge index and source route have been
registered for this module. The source uses no `sorry`, `admit`,
`axiom`, `native_decide`, `unsafe`, or new axioms. Its `#print axioms`
commands expose the relevant transitive dependencies; **strict CI's
successful compilation and axiom audit remain required**. The initial
weighted [run](https://github.com/dovvnloading/loops-research-archive/actions/runs/46143614954)
failed precisely at `normalized_step`, because one denominator cancellation
was not provided the explicit orbit nonzero fact. The repair is committed;
**the initial failure is not concealed or counted as validation**. Check the
most recent `Weighted spectral mathlib proofs` run on this PR for its
replacement verdict.

## Dependencies

- Still-open ledger row `UNIVERSAL_PROTECTED_TOWER_CLOSURE` only as the
  stated gap, not as an assumed mathematical theorem. The archive's written
  `UPTCR_IMPLIES_MLC` is a conditional reduction, not a formalized proof of
  its antecedent.
- The actual `QuadraticEscape.orbit`, its bounded-orbit escape
  characterization and continuity, and its escape bound.
- Mathlib complex arithmetic, norm inequalities, limits, topology,
  and the repository's fixed Lean 4.32.0 / Mathlib project.
- The classical compact monotone-quotient endpoint, previously formalized
  in `QuadraticMonotoneFiberTopology.lean`; no KKL tower machinery imported.

## Boundary

This packet **does not prove MLC or UPTCR**, does not close H1–H4, and
does not exhibit a new infinitely renormalizable parameter or a
nontrivial combinatorial fiber satisfying the half-plane barrier.
The resulting pointwise local-connectivity statement is conditional
on the **explicit specified map** `q` and its properties. The canonical
pinched-disk quotient and identification of its fibers with any chosen
combinatorial relation are **not constructed** in Lean here.
No derivative asymptotic is claimed for all parameters of `M`.
Without a successful weighted Lean compile and transitive axiom audit,
the submitted formal proof remains unvalidated. No archive ledger or
workflow status is changed.

## Attribution

Investigation, source-screen and formalization: OpenAI ChatGPT GPT-6.
Human specialist review: none. All cited classical and archival work
is credited in [CANDIDATE.md](CANDIDATE.md). Contribution under the
repository's CC0 conditions.
