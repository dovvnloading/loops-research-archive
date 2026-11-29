---
ledger: H3_COERCIVITY
result:
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h3-normalized-radius-budget-20261129"></a>

# An actual normalized inverse-disk construction at unbounded return depth

## Claim

Attack the quantitative part H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY of
the parent PR #303. Fix an actual regular orbit x_i=F_c^i(x), i<n, and
a prescribed nonzero physical input scale A_0. Define A_(i+1)=2*x_i*A_i.
For nonzero x_i, b_i=A_i/(2*x_i). The actual normalized tail polynomial
p_n(z)=(F_c^n(x+A_0*z)-x_n)/A_n satisfies
p_0(z)=z, p_(i+1)=p_i+b_i*p_i^2. If sum_{i<n}|b_i|<=1/100 then on the
closed disk |z|<=2, the deviation p_n-id has Lipschitz constant at most
12*sum|b_i|<=0.12, with |p_i(z)|<=3 for every i. In particular p_n is
univalent there, with lower Lipschitz bound 3/4 and upper 5/4; its image
contains the closed unit disk. Construct its actual holomorphic inverse
on that disk with uniform lower and upper Lipschitz bounds independent of
n, and identify the normalized critical-return graph by applying the
same argument to the regular tail starting at c, with A_0 equal to the
square of the declared physical critical-source scale. This is one
explicit sufficient orbit condition for the new quantitative chart
obligation, not an inference from bounded H3 potentials.

## Evidence

Candidate before formalization. Closest classical results are the
holomorphic inverse function theorem, Koebe distortion and pullback
distortion estimates for univalent maps. Compare the actual finite
quadratic recurrence and the explicit single finite-sum hypothesis;
the proof will not assert that the general distortion theorem or
classical complex bounds are new. The point is to prove an actual chart
construction under a concrete orbit-dependent numerical budget rather
than a hypothesis of pre-existing univalence or a fixed normalized disk.

## Dependencies

Parent PR #303 and the actual quadratic iterate lemmas in the weighted
Lean project. This stacked PR is based on the parent contribution branch
so its own diff is only the new analytic attack. No open ledger row is
invoked as a proved theorem.

## Boundary

No derivation of the budget from the source's calibrated potential,
incidence or congestion has yet been proved. No claim of uniform
admissibility for arbitrary virtual or sectorial returns, full H3,
or MLC. No ledger change proposed at this draft stage.

## Attribution

Classical complex inverse function theorem, univalent distortion
theory, and the actual quadratic recurrence used in the parent PR.
