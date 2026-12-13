---
ledger: H3_COERCIVITY
result: partial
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

### Source-level elementary-return subcase (candidate before formalization)

For a genuine one-step regular return of the actual quadratic, keep the
declared anchor x != 0, nonzero affine source scale a, target scale
2*x*a, and the prescribed source equal to the component through x of
the full preimage of the round target disk of radius |2*x*a|.
If this actual component is univalent, the target disk cannot contain
the physical critical value c. Indeed every open preimage component
of that disk maps onto it (properness and openness of the actual
quadratic); a component reaching c contains 0 and cannot be univalent.
Consequently |2*x*a| <= |x|^2 and |a/(2*x)| <= 1/4.
This uses the degree-one stage condition of a genuine selected
return, not a numerical lower bound on orbit distance.

In the prescribed coordinates p_b(z)=z+b*z^2 and b=a/(2*x).
For every |b|<=1/4 construct
s_b(w)=the square root of 1+4*b*w nearer to 1, and
g_b(w)=(s_b(w)-1)/(2*b) for b != 0, or g_0(w)=w.
For |w|<1 the chosen root lies in |s-1|<1, is analytic,
and the inverse equation is p_b(g_b(w))=w. On the full unit disk
|g_b(w)|<=2|w|, and for any |u|,|v|<=r<1,
  (1/2)|u-v| <= |g_b(u)-g_b(v)| <= |u-v|/(1-r).
No absolute smallness of b is required. Identify the chart on the
prescribed univalent component using its connected image and the
uniqueness of its inverse. The initial critical map itself is exactly
z^2 in the prescribed derivative-of-power normalization; a degree-two
return with just one regular tail step uses the same g_b as a
power-coordinate inverse.

This proves uniform analytic nondegeneration on every fixed interior
subdisk for this explicit class of actual affine-normalized elementary
returns. It does not choose a smaller physical source scale to force
the budget. Classical comparison: elementary quadratic inverse and
the local holomorphic inverse theorem. For longer genuine univalent
returns, classical normalized univalent distortion gives a local
compact-disk conclusion provided the physical affine scales and
target disk are prescribed as above; that full univalent distortion
theorem is not formalized in this repository. No claim of priority
over it.

The source's `QL_RETURN_FACTORIZATION` licenses actual univalent
stages at genuine ql endpoints. It does not prescribe a common
affine round-disk atlas for all four regimes, nor a uniform positive
physical chart radius relative to the marked scales. Thus this
subcase must not be counted as discharge of the entire H3 quantitative
part without proving that further source link.

### Arbitrary-depth positive-coefficient subcase (candidate before formalization)

The preceding elementary class is not the only possible source-level
subcase. Consider an actual regular selected return with the already
prescribed derivative-normalization A_n, connected preimage component
through zero, and univalent restriction onto the full normalized unit
target disk. Suppose the actual derivative-scaled coefficients
b_i=A_i/(2*x_i) are nonnegative real (the explicit class under study).
There is no lower bound on any |x_i|. In the normalized coordinates
p_n is a real polynomial, the component through zero is invariant
under complex conjugation, and its selected inverse at -r (0<r<1)
is real. Every intermediate p_i(z) is strictly negative: a nonnegative
intermediate value would remain nonnegative under all the subsequent
maps z -> z+b_i*z^2. Thus, writing t_i=-p_i(z)>0,
t_(i+1)=t_i-b_i*t_i^2>0, t_n=r. The exact inequality
1/t_(i+1)>=1/t_i+b_i gives sum_{i<n}|b_i|<=1/r.
In particular r=1/2 gives the depth-independent budget <=2 from the
actual selected univalence, rather than an extra orbital-distance
bound. This proves the small budget for the explicitly retained
subdisk with radius 1/200, in the original prescribed coordinates:
the rescaled polynomial has coefficients b_i/200, and its inverse
on that target subdisk is obtained by rescaling the constructed
budget inverse. Actual component membership must be verified.

For a stronger interior estimate, compare the real inverse histories
of -r and -r' where 0<r<r'<1. On the selected real branch,
0<=b_i*t_i(r')<1/2, because the derivative of every intermediate
step is nonzero along the connected inverse interval from zero.
The ratios u_i=t_i(r)/t_i(r') are in (0,1), increase with i, and
satisfy u_(i+1)-u_i >= (1-r/r')*b_i*t_i(r). Consequently
sum b_i*t_i(r) <= (r/r')/(1-r/r'). The boundary estimate for
z -> z+b_i*z^2 at |z|=t_i(r) keeps the complex inverse histories
inside those actual disks over compact target subdisks. The
factorization of two-point differences then gives depth-independent
two-sided distance estimates, using 1+y<=exp(y) and
1/(1-y)<=exp(y/(1-r/r')) for y<=r/r'. This is a constructive
positive-coefficient distortion argument, rather than a
claim about arbitrary H3 orbit phases. Closest classical result:
Koebe distortion for the already univalent normalized inverse.
The absolute sum bound uses the additional real positivity and
is not a consequence of Koebe alone.

The phase/sign restriction defines a genuine explicit class of
actual normalized polynomial returns; the source H3 bounds do not
currently imply that all checkpoints belong to this class.

### Continuation on PR #325 (draft; awaiting kernel check)

The exact head of #309 was inherited, and the new PR targets main rather
than the old stacked base. The old intake failures were caused by the
comparison against that stale base, including unrelated merged status
records and a second ledger target. The old weighted log
(job 141259465432) reports the induction argument order and the parser
ambiguity at the real inequality in H3PositiveReturnRadii. These were
repaired in c3e5f30995615fdb6783c38b93e60d12932f5ed2. No trust checks
or ledger records were modified.

The new scaled-ray construction uses a complex q != 0. Dilation
z -> q*z carries the entire selected component for coefficients q*b_i
onto the selected component for b_i over the disk of radius |q|.
If q*b_i are nonnegative real and that enlarged component is univalent,
the real reciprocal telescope gives |q| sum |b_i| <= 1. In particular
a 100-fold target collar implies the 1/100 budget in the ORIGINAL
normalization, so the original prescribed unit disk has the full
closed-disk bounds in SelectedReturn.realizes and diskBounds 2 (1/2).
This includes complex coefficients on a common ray (not arbitrary
independently varying phases). The candidate declarations are
selected_component_scale, scaled_ray_selected_budget,
actual_scaled_ray_budget, collared_ray_return_chart, selected_inj_of_budget,
collared_ray_return_exists, collared_ray_atlas_uniform and
collared_ray_atlas_limit. The explicit local witness uses any actual
quadratic parameter and any regular anchor x != 0 with one step,
source scale x/10000, target scale 2*x*(x/10000), and the entire
selected preimage component. The chosen chart is a local restriction,
not an assertion about a prescribed chart in a full marked tower.

This is an attack on the local quantitative part of H3, not an
accepted ledger decomposition. In particular, the source's
UPTCR-5 concerns the full marked checkpoints of Section 3, with
UPTCR-1 through UPTCR-4 supplying their physical data. At the base
main commit 8e5326bfa7f274ce98e1286869b328d5fa8e76cd, H1_MARKED_CONSTRUCTION
and MBTT are still open; neither is used as a theorem. The Lean
SelectedReturn type does not by itself encode the source's complete
marked checkpoint. The witness above establishes nonemptiness only
for actual local returns. It cannot be used as a witness for a full
UPTCR checkpoint. The complementary actual chart class, the source
identification/nonemptiness of a checkpoint class, and
H3_MARKED_ATLAS_AND_OBSERVABLE_REALIZATION are still open. No ledger
change is requested unless a genuine source-level decomposition is
proved.

## Evidence

The formal statements include `safe_history_below`, `safe_ratio_budget`
and `selected_relative_budget` in `H3PositiveReturnRadii.lean`, and
`actual_positive_regular_subdisk` in `H3PositiveReturnBudget.lean`.
The latter is conditional on the stated positive regular return hypotheses.
The Lean source is in `formalization/weighted/`. Reproduce with
`lake build H3PositiveReturnRadii H3PositiveReturnBudget` in that directory.

Closest classical results are the
holomorphic inverse function theorem, Koebe distortion and pullback
distortion estimates for univalent maps. Compare the actual finite
quadratic recurrence and the explicit single finite-sum hypothesis;
the proof will not assert that the general distortion theorem or
classical complex bounds are new. The point is to prove an actual chart
construction under a concrete orbit-dependent numerical budget rather
than a hypothesis of pre-existing univalence or a fixed normalized disk.

## Dependencies

The inverse graph assembly from #303 is included here alongside the
actual quadratic iterate lemmas in the weighted Lean project. No open
ledger row is invoked as a proved theorem.

## Boundary

No derivation of the budget from the source's calibrated potential,
incidence or congestion has yet been proved. No claim of uniform
admissibility for arbitrary virtual or sectorial returns, full H3,
or MLC. No ledger change proposed at this draft stage.

## Attribution

Classical complex inverse function theorem, univalent distortion
theory, and the actual quadratic recurrence used in the parent PR.
