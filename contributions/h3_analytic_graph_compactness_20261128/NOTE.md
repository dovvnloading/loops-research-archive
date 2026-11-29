---
ledger: H3_COERCIVITY
result:
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

# Analytic branch-graph construction (discarded candidate)

## Claim

The candidate stated before formalization in the initial draft commit was
coherent finite-depth convergence of inverse graphs of actual quadratic
iterates. It has been discarded under the requested classical-result screen.
No contribution result is claimed.

## Evidence

For f_c(z) = z^2 + c, at each fixed k the inverse graph is given by
P_k(c,z,w) = f_c^k(z) - w = 0. Induction on k gives polynomial coefficients
in c and w and monicity of degree 2^k in z. When (c_j,w_j) tends to (c,w),
the polynomials converge uniformly on any fixed circle in the z-plane.
Choose pairwise disjoint circles around the distinct roots of P_k(c,z,w)
with no zero on their boundaries. Rouche's theorem gives precisely the
limiting multiplicity within each circle for all sufficiently large j.
Taking arbitrarily small circles yields continuity of the multiset of roots.
The parent projection z -> f_c(z) is polynomial and preserves the inverse
graph equation at the previous level. Thus the proposed fixed-depth
construction is classical polynomial-root continuity, with elementary
compatibility of projections, not a new analytic coercivity result.

The genuinely missing step is to construct uniform nondegenerating analytic
domains and compatible marked branch maps for selected returns whose depths
are unbounded, from the actual calibrated potential and normalized incidence
hypotheses. The fixed-depth argument provides no such bounds. No proof of
that step, nor a strictly smaller proved decomposition of the ledger
statement, was obtained.

## Dependencies

H3_COERCIVITY, master_transition.md M6. No open obligation was assumed
as a theorem. No new Lean source was written.

## Boundary

No ledger change is supported. All four principal open obligations remain
open. Draft intake passed, but that is not proof validation. The local
execution environment has no Lean, Lake, GitHub CLI, or network access for
cloning the repository. The draft is being closed rather than promoted.

## Attribution

Classical Rouche theorem and continuity of polynomial roots, e.g. Brian
Conrad, Continuity of Roots, Lemma 3.1 and Theorem 3.2:
https://math.stanford.edu/~conrad/248APage/handouts/algclosurecomp.pdf
and Alen Alexanderian, On continuous dependence of roots of polynomials on
coefficients, Theorem 2.2:
https://aalexan3.math.ncsu.edu/articles/polyroots.pdf .
For the distinct renormalization compactness and rigidity context see
Mikhail Lyubich, Geometry of quadratic polynomials: moduli, rigidity and
local connectivity, https://arxiv.org/abs/math/9309215 .
