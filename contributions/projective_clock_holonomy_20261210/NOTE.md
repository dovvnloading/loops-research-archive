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


## Second attack, December 11: ramified polynomial clocks and the exact degree price of delay

The first two projective modules, revision 9d67b452a950e00b1c28d4116640cf07c9be6b1f, passed the full weighted Lean build and transitive dependency audit ([run 48710508612](https://github.com/dovvnloading/loops-research-archive/actions/runs/48710508612)), as well as contribution intake, model-to-geometry coverage and research validation. This is a separate extension on the same obligation, not a promotion of H4.

### The new theorem

Let $P_0,\ldots,P_L$ be arbitrary nonconstant complex polynomials, with no injectivity or univalence hypothesis, and
$$
P_{j+1}\circ f_c=f_d\circ P_j\qquad (0\le j<L).
$$
Degree comparison makes all chart degrees equal to an integer $m>0$. If $c\ne d$ and $L\ge2$, then
$$
\boxed{2^{L-2}\mid m.}
$$
In particular $L\le2+\nu_2(m)$, a sharper threshold than the bound using $\log_2 m$. For arbitrary nonzero unequal parameters the minimum possible degree for $L$ edges is exactly $2^{L-2}$. No uniform lower bound on the leading coefficient is used in the exact theorem. The charts may be ramified; their degrees need not be specified in advance. This is a precise complexity cost of postponing parameter identification.

### Proof: a binary factor buys exactly one clock

An edge gives $P_j(-z)^2=P_j(z)^2$. The polynomial ring is a domain, so $P_j(-z)=P_j(z)$ or $P_j(-z)=-P_j(z)$, with sign prescribed by the parity of its degree. If $m$ is even, each nonterminal chart has a factorization $P_j=A_j\circ f_c$: collect even powers and translate the resulting polynomial's input by $-c$. Cancellation on the right of the edge gives $P_{j+1}=f_d\circ A_j$. For adjacent nonterminal charts,
$$
A_{j+1}\circ f_c=P_{j+1}=f_d\circ A_j.
$$
Thus an $L$-edge chain of degree $m$ becomes an $(L-1)$-edge chain of degree $m/2$. These are identities of actual polynomials. Iterate until the degree becomes odd or the chain has only two edges.

### Odd degree: a ramification argument, not a projective argument

Suppose there are three edges and $m$ is odd. The three source charts $P_0,P_1,P_2$ are odd. Write $P_j(z)=z B_j(z^2)$ for $j=0,1$. Substitution into the edges gives, for $P=P_1$ and for $P=P_2$, factorizations
$$
P(z)-d=(z-c)U(z)^2,\qquad
P(z)+d=(z+c)V(z)^2.
$$
The second follows by reflection. They imply $P(c)=d$. If $c=0$, oddness gives $d=0$. If $d=0$ but $c\ne0$, the two expressions for $P$ have opposite multiplicity parity at $c$ (odd from the left, even from the right). This is impossible.

Assume then $c,d\ne0$. The case $m=1$ is the two consecutive linear scales computation: $P_1=az$, $P_2=bz$, $ac=bc=d$, and the middle edge gives $b=a^2$, hence $a=b=1$ and $c=d$.

For $m>1$, both $U,V$ have degree $(m-1)/2$. They are coprime, by the explicit Bezout relation obtained by subtracting the factorizations and dividing by $2d$. Each divides $P'$ by the product rule, so $UV\mid P'$. Their product has exactly degree $m-1$, the degree of $P'$ over the complex numbers. Consequently
$$
P'=kUV,\qquad k\ne0.
$$
All critical values of $P$ are therefore among $\{d,-d\}$, and $P'(c)\ne0$: cancelling $U$ from its derivative formula gives $U+2(z-c)U'=kV$; if $U(c)=0$, then $V(c)=0$ would give both $P(c)=d$ and $P(c)=-d$. The derivative at $c$ is $U(c)^2\ne0$. Similarly, the only unramified preimage of $-d$ can be $-c$.

There is a root $x$ of the nonconstant $U$ for $P=P_1$, so $P_1(x)=d$ and $P_1'(x)=0$. Oddness gives $x\ne0$. Differentiating the middle edge gives
$$
xP_2'(x^2+c)=P_1(x)P_1'(x)=0.
$$
It follows that $d^2+d=P_2(x^2+c)\in\{d,-d\}$. Since $d\ne0$, necessarily $d=-2$.

Now evaluate the middle edge and its derivative at $c$. We have $P_2(c^2+c)=-d$, and
$$
cP_2'(c^2+c)=dP_1'(c)\ne0.
$$
The unique possible unramified preimage of $-d$ under $P_2$ is $-c$, so $c^2+c=-c$. As $c\ne0$, this gives $c=-2=d$. This finishes the odd-degree theorem, including the nonlinear Chebyshev exception to linearity (not to parameter equality).

For unequal parameters, a three-edge chain of odd degree is impossible. Induction by peeling now proves the divisibility theorem.

### Sharpness: a constructive delay line

Start from the two-edge affine alias of the first theorem, for $c,d\ne0$. Given any chain $P_0,\ldots,P_L$, define
$$
Q_0=P_0\circ f_c,\qquad Q_{j+1}=f_d\circ P_j\quad(0\le j\le L).
$$
This is an $(L+1)$-edge chain, and every degree doubles. At the initial edge the identity follows from the definition of $Q_0$; every later one is obtained by applying $f_d$ to the prior edge. After $k$ lifts the degree is $2^k$, and there are $k+2$ edges. Together with the lower bound this proves sharpness. The zero-parameter cases were included in the obstruction but not in the constructive sharpness statement.

### Finite observations and the new H4 question

For charts of degree at most $B$, the residual of each edge is a polynomial of degree at most $2B$. Thus $2B+1$ distinct finite probe points per edge, independently chosen, certify the full edge. If $B<2^k$, a chain of $k+2$ such comparisons with nonconstant initial chart forces $c=d$. The Lean endpoint probe_budget_rigid has those hypotheses and no exact global semiconjugacy assumption.

This shifts the proposed realization from projective frames to polynomial observations of a bounded or sufficiently slowly growing degree. There is no claim that the protected tower supplies exact polynomial observations. A possible later bridge is to prove that analytic comparisons of sufficiently many consecutive actual quadratic steps can be replaced, with controlled errors and noncollapse, by polynomial charts of degree below the exponential delay threshold. The compactness argument of the first part would need an appropriate coefficient normalization and probe-separation or interpolation control, and a degree bound fixed as the defect tends to zero.

The polynomial restriction is essential: the rational map $z+z^{-1}$ intertwines $f_0$ and $f_{-2}$ exactly at all times (Joukowski identity; already formalized in BlindInverseCloud). So this extension does not imply an analogous theorem for arbitrary rational charts, general holomorphic charts, or arbitrary quasiconformal equivalences.

### Lean and independent verification

The additional registered modules are PolynomialClockParity.lean (parity and exact factor extraction), PolynomialClockRamification.lean (two-fiber ramification exhaustion and odd-degree theorem), and PolynomialClockDelay.lean (induction, finite probes, and exact optimal constructions). Public endpoints: unequal_degree_dvd, degree_budget_rigid, probe_budget_rigid, sharp_delay, sharp_minimum. Kernel validation is through the existing weighted CI; a draft is not a successful kernel check.

An independent standard-library coefficient-arithmetic enumeration, [check_polynomial_delay.py](check_polynomial_delay.py), ran locally. It inspected 264,960 initial chart/parameter triples over F5 and F7, 143,818 exact transitions, 4,768 unequal prefixes of length at least two, and 80 explicit optimal constructions through degree 16. No counterexample to the divisibility law was found in the tested degrees (each below the field characteristic); this is finite regression, not the proof over C. The construction test separately uses exact coefficients even at higher degrees. At degree 3 and degree 5, the maximum unequal clock length in the tested fields was two; at degree 6 it was three; at degree 4 it was four.

### Literature and status

The coprime-degree decomposition problem is classical (Ritt's second theorem; see F. Pakovich, *Generalized Ritt theorem and moment problem*, Compositio Math. 2013, for a modern statement). The proof above does not invoke that theorem: it directly uses parity, explicit Bezout factors and derivative degree. The specific proposed contribution is the sharp non-autonomous finite clock/degree law, including its divisibility rather than just size threshold, and finite-observation interface. No priority claim is made without a full literature search. All newly stated mathematical results have Lean proof scripts; current revision is subject to kernel validation. H4 and MLC remain open; no ledger edits or new workflows.


## Third attack: the rational denominator is itself a clock

The polynomial-only obstruction can be removed for every nonzero source parameter. First the zero/nonzero pair has a sharper polynomial theorem. If exactly one of $c,d$ is zero, two edges of odd degree are impossible: for $d=0$ the reflected square factors contradict multiplicity parity at $c$; for $c=0$, the odd middle chart evaluated at zero forces $d=0$. The same binary peeling induction therefore gives
$$
L\ge1,\quad c\ne d,\quad cd=0
\quad\Longrightarrow\quad 2^{L-1}\mid m.
$$
The bound is attained for every such pair by lifting the single affine edge $P_0(z)=z$, $P_1(z)=z+d-c$.

Now let $R_j=A_j/B_j$ be arbitrary nonconstant rational comparison maps written in coprime polynomial form with monic denominator. A transition means the cross-multiplied identity
$$
(A_{j+1}\circ f_c)B_j^2=(A_j^2+dB_j^2)(B_{j+1}\circ f_c).
$$
The two numerator/denominator pairs on either side before cross multiplication are coprime: composition preserves a Bezout relation, taking powers preserves coprimality, and adding a denominator multiple to a numerator does not change it. Thus the two denominators divide one another. They are both monic (the source quadratic is monic), so they are identical:
$$
\boxed{B_{j+1}\circ f_c=B_j^2.}
$$
This is an actual polynomial clock from $c$ to $0$, not a metaphor. If $c\ne0$, the improved zero-pair theorem gives
$$
\boxed{2^{L-1}\mid\deg B_0.}
$$
The statement includes degree zero. All denominator degrees agree. Any chain of rational degree $m<2^{L-1}$ must therefore have denominator one at every clock. Applying the polynomial theorem proves the same sharp size threshold $m\ge2^{L-2}$ for unequal nonzero source and nonzero target; if the target is zero, the denominator debt and the zero-pair polynomial theorem instead give the sharper $m\ge2^{L-1}$. The first threshold is attained by the polynomial constructions, which are valid rational charts. The theorem is not asserting that $2^{L-2}$ divides the full rational degree in the finite-pole case; it divides the denominator degree, and the lower bound on full degree follows.

The source parameter condition is essential, not cosmetic. At $c=0,d=-2$, the rational Joukowski map $z+z^{-1}$ of degree two intertwines every clock. This known identity is already formalized in the archive. Thus the correct result is source-asymmetric. For the MLC setting the parameter $0$ is an interior point, not a difficult infinitely renormalizable boundary case.

For rational degree at most $B$, each side of the cross-multiplied identity has degree at most $4B$. Hence $4B+1$ distinct finite probes per edge, including possible poles, certify the exact identity. If $B<2^{L-2}$, this finite comparison forces parameter equality for every nonzero source parameter. In contrast to the first projective approach, there is no fixed chart degree, injectivity, or conformality hypothesis beyond the specified degree budget and nonconstancy. This gives a concrete target for a future protected-tower comparison: a coherent rational approximation with algebraic complexity growing slower than the exponential hiding threshold. The approximate version still needs a fixed finite degree cap at each tested horizon and a compact noncollapse/cancellation argument; it is not inferred merely from pointwise approximability.

The new Lean module RationalClockDebt.lean proves the zero-pair obstruction and sharp construction, the exact reduced denominator identity, denominator debt, rational size threshold, sharp nonzero-pair construction and finite rational probe criterion. Public endpoints: zero_pair_degree_dvd, sharp_zero_pair, rat_edge_den_exact, denominator_debt, rational_budget_rigid, sharp_rational_delay, rational_probe_budget. This is submitted for the same weighted kernel check and audit, without a ledger promotion.
