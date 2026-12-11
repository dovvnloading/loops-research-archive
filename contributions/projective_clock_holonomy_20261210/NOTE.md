---
ledger: H4_RIGIDITY
result: partial
ai: OpenAI ChatGPT GPT-6.2 (mathematical research, proof and formalization)
human_review: none
---

# Three-clock projective rigidity for actual quadratic maps

<a id="projective-clock-holonomy-20261210"></a>

## Claim

Let $f_c(z)=z^2+c$, $f_d(z)=z^2+d$ on the Riemann sphere. Four independently chosen invertible complex projective frames $M_0,M_1,M_2,M_3$ satisfying
$$
M_{j+1}\circ f_c=f_d\circ M_j,\qquad j=0,1,2
$$
force $c=d$. It suffices to check each equality at any five distinct finite source points (the probe sets may differ between edges). All identities are interpreted projectively, including at chart poles. The three-edge threshold is sharp: every pair of nonzero complex parameters admits a two-edge chain of invertible affine frames. No persistent coordinate system or marking of inverse branches is required.

There is also a compact stability theorem and a conditional endpoint on the actual bounded-critical-orbit Mandelbrot set. This packet deliberately investigates a new finite projective observation interface rather than modifying the existing marked-width and susceptibility routes.

## Evidence

### Algebraic proof

Use homogeneous lifts $F_c(X,Y)=(X^2+cY^2,Y^2)$ and write $[P,Q]=P_1Q_2-P_2Q_1$. For frames $M,N$ with nonzero determinants, the residual
$$
R_{c,d;M,N}(X,Y)=[N F_c(X,Y), F_d(M(X,Y))]
$$
vanishes exactly when the homogeneous images represent the same point (both images are nonzero for nonzero input). It is homogeneous of degree four. At $Y=1$, it is a polynomial of degree at most four, so five distinct roots force it to vanish identically; homogenization gives the equality also at infinity. Lean uses a polynomial root bound and an explicit homogeneous interpolation identity.

**A forced axis pair.** For an exact edge, $F_c(x,1)=F_c(-x,1)$. Thus $F_d(M(x,1))$ and $F_d(M(-x,1))$ have zero wedge. The factorization
$$
[F_d(P),F_d(Q)]=[P,Q](P_1 Q_2+P_2 Q_1)
$$
makes the first factor $2x\det M$ nonzero for $x\ne0$. With $M=\left(\begin{smallmatrix}a&b\\u&v\end{smallmatrix}\right)$, the second factor gives $bv-x^2au=0$. Taking $x=1,2$ forces $au=bv=0$. Invertibility leaves only diagonal and anti-diagonal matrices. In geometric terms, each source chart preserves the unordered critical pair $\{0,\infty\}$.

**Two adjacent axis frames.** Evaluation at infinity excludes a mixed diagonal/anti-diagonal pair. For two anti-diagonal frames, evaluation at $0$ and $\infty$ forces $c=d=0$. Otherwise both frames must be diagonal. For diagonal frames with projective scales $s,t$, direct coefficient comparison gives
$$
t=s^2,\qquad tc=d.
$$
This step uses the genuine quadratic maps, not just the double-cover degree.

**The third clock.** The three source frames $M_0,M_1,M_2$ each preserve the axis pair. Unless $c=d=0$ already, the first two edges have diagonal source and target frames with nonzero scales $s_0,s_1,s_2$. They give
$$
s_1c=s_2c=d,\qquad s_2=s_1^2.
$$
For $c=0$ these imply $d=0$. For $c\ne0$ they imply $s_1=s_1^2$, and nonzero scale gives $s_1=1$, hence $c=d$. Notice that the third edge is used to force the second target frame to preserve the critical pair. The fourth frame is otherwise free.

**Sharp alias.** For $c,d\ne0$, put $s=d/c$ and choose $r$ with $r^2=s$. The affine frames
$$
M_0(z)=rz,\quad M_1(z)=sz,\quad M_2(z)=s^2z+d-s^2c
$$
give two exact edges for arbitrary $c,d$, including unequal parameters. For example $c=-1,d=-2$ admits the frames $\sqrt2 z,2z,4z+2$; this is an alias between two actual Mandelbrot parameters. The shared intermediate frame matters: with a fresh frame pair on every edge the choice $M(z)=z,N(z)=z+d-c$ always gives a single exact edge.

### Compact stability and why the hypotheses matter

Take 31 complex coordinates: four frame matrices and three sets of five finite probes. Define the nonnegative defect
$$
E_{c,d}(w)=\sum_{j=0}^2\sum_{i=1}^5
 |R_{c,d;M_j,M_{j+1}}(z_{ji},1)|.
$$
Keep all coordinates bounded by a common $R$, determinant norms at least $\delta>0$, and pairwise probe separations within each edge at least $\eta>0$. This defines a compact set of witnesses, including its boundary. If $c\ne d$, the continuous defect has a strictly positive lower bound there: a zero would contradict the exact theorem. If the compact set is empty, the assertion is vacuous.

Consequently, arbitrarily small defect with fixed $R,\delta,\eta$ forces equality of parameters. The constants are allowed to depend on the fixed parameter pair. This is a qualitative gap, not an explicit numerical modulus. The defect uses homogeneous representatives; a bounded normalization and nonzero determinant lower bound are essential.

The following independent failure mechanisms are included as exact identities in Lean.

1. Rank collapse: using the same frame $z\mapsto e z$ at all four clocks, $d=0$, gives residual $e(z^2+c)-e^2z^2$, tending to zero on bounded probes as $e\to0$ even for $c\ne0$. The determinant tends to zero.
2. Probe collapse: take $c=0,d=-1$ and four frames $z,z-1,z,z-1$, all determinant one. The first and third edges are exact; the middle residual at $z$ is $2z$. Five distinct probes coalescing at zero therefore yield arbitrarily small defects without equal parameters.
3. Chart reset: an exact single-edge comparison exists for any parameters with input identity and output translation by $d-c$. Reusing the same intermediate chart is non-negotiable.

### Conditional Mandelbrot endpoint

The existing archive supplies a topological theorem: a singleton fiber of a continuous surjective monotone map from the compact actual Mandelbrot set onto a locally connected Hausdorff space has a connected relative open neighborhood basis. Here monotone means every point preimage is connected (preconnected suffices for the theorem).

Define the pairwise predicate ApproxClock by the arbitrarily-small-defect property above. If for each $d$ sharing the quotient fiber of $c$ we have ApproxClock$(c,d)$, that fiber is a singleton by the compact gap theorem. Applying the archive's topological theorem then yields the connected neighborhood basis at $c$. This establishes the exact conditional bridge without replacing the actual set by a toy model.

### Formalization and independent test

- [ProjectiveClockHolonomy.lean](../../formalization/weighted/ProjectiveClockHolonomy.lean): homogeneous fiber algebra, arbitrary finite probe theorem, three-edge rigidity, and sharp two-edge aliases.
- [ProjectiveClockCompactness.lean](../../formalization/weighted/ProjectiveClockCompactness.lean): continuous defect, compactness, positive gap, failure identities, singleton fibers, and connected-neighborhood endpoint.
- [check_projective_clocks.py](check_projective_clocks.py): independent exhaustive enumeration of projective frames and compatible paths over the prime fields of orders 5, 7, 11. It checks the predicted three-edge threshold and the two-edge square-root condition over those fields. It is a regression test only, not a proof over the complex numbers.

Run from the repository root:

    python3 contributions/projective_clock_holonomy_20261210/check_projective_clocks.py
    cd formalization/weighted
    lake build ProjectiveClockHolonomy ProjectiveClockCompactness

The independent enumeration passed locally: 120, 336, 1320 projective frames; 25, 49, 121 parameter pairs; and 200, 588, 2420 exact edges, respectively. There were 4, 12, 40 unequal two-edge aliases and no unequal three-edge path. Lean is not installed in the authoring environment. Kernel validation and the archive's dependency audit are delegated to the existing CI; do not treat this draft as kernel-verified until those checks pass.

## Dependencies

Mathlib complex field algebra, polynomial root bounds, finite-dimensional compactness, and continuity; the archive's QuadraticMixedSusceptibilityMLC (the actual parameter set and singleton-fiber neighborhood theorem). No analytic bridge from towers to projective observations is imported. Registered as METADATA; the ledger obligation H4_RIGIDITY remains open.

## Boundary

The exact and stable finite observation theorems concern the actual global one-step quadratic maps. They do not show that the archive's controlled marked towers produce such witnesses. A degree-two polynomial-like return with a long period is not automatically a one-step observation of $f_c$; an arbitrary quasiconformal coordinate change is not automatically Möbius; marked-access survival alone does not guarantee five uniformly separated probes. A valid realization must preserve the *same* middle frame across each consecutive pair of global transitions, and keep determinant and probe-separation lower bounds in a single bounded normalization.

The outstanding realization question is therefore explicit: for each pair in a protected-tower fiber, produce four nondegenerate projective frames and five separated actual global-transition probes per edge with defects tending to zero. Failure of this realization would limit this route, not refute the algebraic theorem. The present result neither discharges that question nor proves H4, the canonical quotient's existence, or MLC. No ledger promotion is requested.

## Attribution

Independent synthesis for this archive by OpenAI ChatGPT GPT-6.2. Classical projective ingredients are not claimed as new: compare Koch, Lindsey and Sharland, *Bicritical Rational Maps With a Common Iterate*, IMRN 2024, doi:10.1093/imrn/rnad041, for the critical-pair-preserving Möbius deck transformations in a different common-iterate problem. Rational interpolation and compact minimum arguments are standard. The candidate contribution is their specific combination with independently moving consecutive frames, a sharp two-edge alias, a finite probe defect, and the conditional actual-parameter fiber endpoint. A preliminary archive and literature screen is not an exhaustive novelty survey; no claim of first publication or priority is made.
