---
ledger: UNIVERSAL_PROTECTED_TOWER_CLOSURE
result: partial
ai: OpenAI ChatGPT GPT-6
human_review: none
---

# Rejected critical-portrait separator; no MLC theorem claimed

**Status: negative candidate screen, not a completed contribution closing a ledger row.**
This is a draft research record. No proposed result below is asserted to be novel, and there is no newly compiled Lean theorem. The label `partial` is provisional for a draft only; the research has not yet met the archive's publication standard.

## Exact standing hypothesis and archive boundary

The archive's proved logical reduction `UPTCR_IMPLIES_MLC` is **conditional on**
the open `UNIVERSAL_PROTECTED_TOWER_CLOSURE` obligation. The latter is the
six-clause *Universal Protected-Tower Compactness and Rigidity Proposition*
for every infinitely renormalizable quadratic parameter: canonical protected
carriers, exact analytic realization, uniformly finite observable response,
universal backward transition with full error, coercive marked compactness,
and actual tower/fiber rigidity with connected relative parameter
neighborhoods. Uniform constants are required across all tower data.
Source: `research/mlc_unified/mlc_closure_proposition.md`,
`contributions/quadratic_fiber_criterion_20261128/NOTE.md`.
The known implication does not prove its antecedent.

## Candidate stated before any formalization

Let `P₀(c)=0` and `Pₙ₊₁(c)=Pₙ(c)²+c` for the actual complex quadratic
family, and `M={c : (Pₙ(c)) is bounded}`. Suppose `q : M → Y` is a
continuous monotone surjection to a Hausdorff locally connected space.
Write `F_c=q⁻¹({q(c)})`. Choose a countable family of finite critical-orbit
tests
`h_k(d)=Re(P_{n_k}(d)-a_k)`, where `n_k ≥ 1` and `a_k ∈ ℂ` are fixed.
The proposed *portrait-wall criterion* said:

* for every `d ∈ F_c` and `k`, `h_k(d) ≠ 0`;
* for every `d ∈ F_c`, `d ≠ c`, some `k` satisfies
  `h_k(d)h_k(c)<0`.

Then `F_c={c}`, so the existing closed-monotone-quotient topology lemma
gives local connectivity of `M` at `c`.

## Proof and rejection

For any fixed `k`, the polynomial `P_{n_k}` is continuous. Hence the
real-valued `h_k` is continuous. The continuous image `h_k(F_c)`
of the connected fiber is connected in `ℝ`. It avoids zero by the first
assumption, and therefore lies entirely in one of `(-∞,0)` and
`(0,∞)`. Consequently **every** `d ∈ F_c` has the same sign as
`h_k(c)`, simultaneously for every `k`. The second assumption implies
that no `d ≠ c` can lie in the fiber. The local-connectivity implication
then follows from `LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber`,
using the already proved compactness of the genuine Mandelbrot set in
`QuadraticMixedSusceptibilityMLC.lean`.

**The candidate is rejected.** The entire new-looking separation
mechanism is merely the intermediate value property for a connected set,
followed by an existing topological theorem. Its hypotheses already encode
an impossible sign variation on a wall-free connected fiber. This does
not constitute a new analytic or combinatorial mechanism and does not
verify the conditions for any previously unresolved parameter.

A stronger putative candidate using real kneading words is likewise not
retained on the present evidence: the classical monotonicity theorem and
rigidity results already handle basic parameter-order separation,
while finite symbolic data are locally constant wherever all selected
test walls are avoided. Inferring MLC for infinitely renormalizable
complex parameters requires an *actual* new mechanism controlling
infinite-depth distinction, not simply an injective-code hypothesis.

## Closest classical sources checked

1. J. Milnor and W. Thurston, *On Iterated Maps of the Interval*, Section
   13, Theorem 13.1: monotonicity of the real quadratic kneading invariant.
   https://websites.umich.edu/~kochsc/MilnorThurston.pdf
2. W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Chapter II,
   Section 10, Theorem 10.1 (attributed there to Sullivan, Milnor, Douady,
   and Hubbard): combinatorial uniqueness for eventually periodic real
   quadratic critical data, with a Thurston-pullback proof.
   https://www.ma.imperial.ac.uk/~svanstri/Files/demelo-strien.pdf
3. D. Schleicher, *On Fibers and Local Connectivity of Mandelbrot and
   Multibrot Sets* (1999): trivial fibers at Misiurewicz points and on
   hyperbolic-component boundaries, and the implication to local
   connectivity. https://arxiv.org/abs/math/9902155
4. C. McMullen, *On the postcritical set of a rational map*, Proposition
   3.1: a precise pullback-contraction characterization. It does not
   supply a quantitative degenerating contraction bound for a sequence
   of actual infinitely renormalizable approximants.
   https://people.math.harvard.edu/~ctm/papers/home/text/papers/postc/postc.pdf

The existing archive's mixed-susceptibility criterion is explicitly
excluded as another research avenue in this investigation:
`contributions/quadratic_fiber_criterion_20261128/NOTE.md`.

## Dependencies

`UNIVERSAL_PROTECTED_TOWER_CLOSURE` is **open**;
`UPTCR_IMPLIES_MLC` is the archive's conditional implication.
The rejected sign argument uses only continuity, connectedness and
the already formalized compact/monotone-topological endpoint.

## Boundary

No genuinely new criterion, obstruction, or reduction meeting the
request has been proved. No new parameter class, nontrivial fiber, or
pointwise MLC case is established. No new Lean module has been
registered or compiled, no CI success is claimed, and the draft must
**not** be represented as a completed mathematical advance.
The full universal tower gate and Mandelbrot local connectivity remain
open. No ledger status change is proposed.

## Attribution

Mathematical antecedents are credited in the source list. This draft's
candidate and rejection were generated by OpenAI ChatGPT GPT-6 without
human review.
