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


## Fourth attack: compactified rational rigidity and the exterior approximation obstruction

The original projective modules passed the full kernel/axiom audit at revision 9d67b45. The subsequent polynomial and rational extensions passed the contribution and registration checks, but their weighted builds were superseded before completion. The new modules below are registered and submitted for kernel verification; none of the later proof scripts is represented as kernel-accepted until that check succeeds.

### A. Rational limit rigidity without a resultant lower bound

Fix a nonzero source parameter $c$, a target $d$, a horizon $L=k+2$, and a degree budget $B<2^k$. The degree budget and horizon are fixed while the error tends to zero. Write each candidate chart as an arbitrary coefficient pair $(A_j,B_j)$ of degree at most $B$. Do not require the pairs to be reduced, do not require the leading coefficients to survive, and do not assume that there is a positive resultant in the limit. Define the raw residual at a finite probe $z$ by
$$
r_j(z)=A_{j+1}(f_c(z))B_j(z)^2-
 (A_j(z)^2+dB_j(z)^2)B_{j+1}(f_c(z)).
$$
For each edge take $4B+1$ distinct finite probes; the probe sets may differ. Normalize the raw homogeneous pairs so that they lie in bounded coefficient space and a continuous nonzero-pair statistic stays uniformly positive at every clock. For example the implemented statistic is the sum of the absolute evaluations of both polynomials at $0,1,\ldots,B$. It is positive for every live pair by the root bound. A nonzero pair is not the same as a reduced pair, and no resultant constraint is introduced.

In a compact limit of witnesses with probe separations bounded below, zero raw residual at all the retained probes gives the polynomial identity on every edge: the degree is at most $4B$. The chart pair may have acquired common factors of arbitrary multiplicity.

The following elementary observation avoids the usual loss of compactness at the resultant divisor. If both pairs on an exact edge are live, their denominators are either both identically zero or both nonzero: substitute one zero denominator into the cross identity, use nonzero numerator and injectivity of composition by $f_c$, then use the domain property. A single initial nonzero evaluation wedge
$$
W_0(x,y)=A_0(x)B_0(y)-A_0(y)B_0(x)
$$
guarantees that the initial denominator is nonzero and its rational map is nonconstant. Consequently all denominators are nonzero. Reduce every pair *after taking the limit*. The canonical RatFunc numerator and denominator have no greater degrees than the raw pair, and the exact cross relation is preserved (multiply by the raw denominators and cancel their nonzero product). The initial wedge ensures positive reduced degree. The rational budget theorem now forces $c=d$.

This proves an actual collapse dichotomy. On any compact live and probe-separated family, for fixed unequal parameters with $c\ne0$, for every $\alpha>0$ there is $\epsilon>0$ such that
$$
\sum_{j,i}|r_j(z_{ji})|<\epsilon
\quad\Longrightarrow\quad |W_0(x,y)|<\alpha.
$$
It suffices to minimize the continuous nonnegative defect on the closed compact subset where the wedge norm is at least $\alpha$. There are no exact zeros there by the preceding argument. The theorem permits common factors, poles, holes and degree drops, but does not permit a raw pair to converge to $(0,0)$ or the probe sets to collapse. The gap is qualitative and can depend on the horizon, degree, parameters and compact family.

The resulting predicate ApproxRationalClock requires only a single initial noncollapsing raw wedge and live, separated, bounded finite data at fixed subthreshold degree/horizon for every tolerance. It does not require a resultant lower bound or all clocks to have distinct anchored values. The new conditional endpoint is a singleton fiber and connected relative open neighborhood basis on the archive's actual compact Mandelbrot locus, for a supplied continuous monotone quotient to a locally connected Hausdorff space. No protected-tower realization is asserted.

Lean: RationalClockCancellation (raw_den_nonzero_iff, normalize_degree, normalize_edge, normalize_anchor_degree, raw_budget_rigid, raw_edge_of_probes); RationalClockLimit (obs_zero_rigid, compact_anchored_gap, compact_collapse_dichotomy, liveGood_compact, parameter_eq_of_approxRationalClock, connected_basis_of_rational).

### B. A universal exterior deception mechanism

The fixed budget and order of limits cannot be discarded in favor of merely small ordinary-value defects along longer and longer clocks. This is not just the old exceptional Joukowski pair. For **every** $c,d$ with $|c|,|d|\le3$, define on the actual forward-invariant exterior $|z|\ge8$
$$
u_0(z)=0,\qquad
u_{n+1}(z)=\frac{c-d+u_n(z^2+c)-u_n(z)^2}{2z},\qquad
H_n(z)=z+u_n(z).
$$
The recurrence uses rational operations only. The exterior is invariant by $|f_c(z)|\ge|z|^2-|c|\ge61$. Induction gives $|u_n(z)|\le1$: the numerator is bounded by $6+1+1=8$ and the denominator norm is at least 16. Let $\Delta_n=u_{n+1}-u_n$. Then
$$
2z\Delta_{n+1}(z)=
 \Delta_n(f_c(z))-(u_{n+1}(z)+u_n(z))\Delta_n(z).
$$
The initial difference is at most $6/16<1/2$, and the right-hand side has norm at most three times the uniform prior difference. Therefore
$$
|\Delta_n(z)|\le\tfrac12(3/16)^n.
$$
An exact cancellation in the genuine dynamical residual gives
$$
H_{n+1}(f_c(z))-H_{n+1}(z)^2-d
 =\Delta_n(f_c(z))-(u_{n+1}(z)+u_n(z))\Delta_n(z).
$$
Including $n=0$, this yields
$$
|H_n(f_c(z))-f_d(H_n(z))|\le 8(3/16)^n
$$
uniformly on the **entire** exterior. No truncation of the forward orbit domain is needed. The chart values are noncollapsed: $|H_n(12)-H_n(8)|\ge2$ by the bound on the corrections. These are ordinary finite values with no poles in the exterior. In particular this controls chordal comparison errors there.

Write $u_n=A_n/B_n$ with initial pair $(0,1)$ and $Q_n=B_n\circ f_c$. A direct polynomial representation of the next correction is
$$
A_{n+1}=(c-d)Q_nB_n^2+(A_n\circ f_c)B_n^2-A_n^2Q_n,
\qquad B_{n+1}=2zQ_nB_n^2.
$$
The denominator has no zeros on the exterior, by the same forward invariance. The maximum raw degree satisfies the bound $D_0=0$, $D_{n+1}=4D_n+1$. The chart itself has numerator $zB_n+A_n$ and denominator $B_n$, so its rational degree is at most $D_n+1\le4^n$. It is genuinely nonconstant by the anchor separation. Reduced degree cannot increase.

Use the same $H_n$ at every clock, set the horizon $L_n=3n+3$ and budget $B=4^n$. Then $B/2^{L_n-2}=2^{-n-1}$. At each edge take any $4B+1$ distinct probes on the exterior. The sum of *ordinary finite-value* residuals over all edges is bounded by
$$
8L_n(4B+1)(3/16)^n
 \le40L_n(3/4)^n
 \le720(7/8)^n\longrightarrow0.
$$
The last inequality uses $(n+1)\le6(7/6)^n$ (Bernoulli's inequality). These witnesses can even use a fixed bounded exterior annulus for their probe locations, though a uniform positive separation between a growing number of probes in a bounded set is impossible. This is a universal counterexample to the proposed naive growing-horizon approximate rigidity inference from ordinary residual decay, subthreshold degree and surviving chart values. The parameters may be arbitrary distinct nonzero boundary parameters of the actual Mandelbrot set. The proof needs no imported Böttcher theorem or parameter motion. It does **not** contradict the fixed-horizon result in A: the degree, horizon, probe separation, and defect normalization differ; in particular ordinary-value residuals are not automatically bounded raw homogeneous polynomial cross products uniformly as degrees grow.

Lean: ClockExteriorApproximation, especially uniform_error, chart_degree_bound, chart_rational_eval, fixed_anchor, degree_below_threshold, all_probe_error, chosen_horizon_error, error_envelope_tends_zero. The new module is independent of the earlier clock-debt modules.

### C. What this changes for H4

The exact complexity law remains a promising rigidity test, but an exterior comparison bridge alone cannot yield it by an unrestricted approximation limit. A viable realization must supply at least one fixed finite horizon with a subthreshold bounded algebraic degree and an actual noncollapse/normalization certificate, or quantitative control of the error relative to a horizon-dependent gap, together with genuinely critical/interior geometric information. The exterior construction shows why proving only coherent exterior holomorphic comparison, or merely arbitrarily long approximate rational comparison, would not suffice. The actual protected tower construction and any uniform analytic realization of these sufficient criteria remain open. The new algebraic compactification removes one apparent obstacle (resultant degeneration) rather than claiming to solve that physical problem.

No ledger change is requested. No priority claim is made. The elementary exterior recursion is related to the usual construction of normalized coordinates at infinity; its explicit all-parameter rational-degree and growing-horizon residual bounds are the point of the contribution.


## Fifth attack: exact reduced pole multiplicities of the exterior aliases

The universal rational exterior approximants have a singularity distribution dictated by the actual critical tree. Assume $c\ne0$ and $c\ne d$, with $|c|\le3$. Let $r(a)$ be the first depth at which the actual forward orbit of $a$ hits zero, or infinity if it never hits. For the *canonically reduced* rational function $H_n$, the finite-pole multiplicity is exactly
$$
\boxed{p_n(a)=2^{\max(n-r(a),0)}-1,}
$$
with zero interpreted when there is no hit before depth $n$. This includes periodic critical orbits; the first-hit convention is essential. The formula is for reduced denominators, not merely the raw product denominator used to construct the rational approximation.

### Noncancellation proof

Use the recurrence in section IV. A local pole order $m$ is certified by a polynomial identity $A V (X-a)^m=B U$, with $V(a)\ne0$ and, for $m>0$, $U(a)\ne0$, where $(A,B)$ is the raw numerator/denominator pair. If $m=0$, the numerator may vanish. Composition with $f_c$ changes the local order by a factor of two at zero and by a factor of one at every other point, since
$$
f_c(z)-f_c(a)=(z-a)(z+a).
$$
At each step, before dividing by $2z$, compare the pole orders of the inherited term $u_n(f_c(z))$ and the squared term $u_n(z)^2$. The constant term cannot cancel a strictly positive pole. A common-denominator local identity with exponent $M=\max(\ell,2m)$ has numerator
$$
(c-d)TV^2(z-a)^M+SV^2(z-a)^{M-\ell}-U^2T(z-a)^{M-2m},
$$
where $U/V$ and $S/T$ are the regular parts of the local and inherited terms. If $\ell>2m$, only the inherited term survives evaluation at $a$; if $2m>\ell$, only the squared term survives. Both are nonzero by the local certificate. This argument works even with spurious common factors in the raw pairs.

Define $w_0(a)=0$ and
$$
w_{n+1}(a)=
\begin{cases}
2^{n+1}-1,&a=0,\\
w_n(f_c(a)),&a\ne0.
\end{cases}
$$
These weights are monotone in $n$; every positive next weight is exactly twice the prior weight plus one. For $a\ne0$, if the inherited weight $w_n(f_c(a))$ is positive it equals $2w_n(a)+1$, so inheritance wins over squaring by one order. If the inherited weight is zero, both terms are regular. Division by $2a$ costs no order. For $a=0$ and $n\ge1$, $c\ne0$ implies $w_n(c)\le2^{n-1}-1<w_n(0)$, so the squared local term wins even after doubling the inherited order at the critical point. Division by $2z$ adds one. The base step at zero has leading coefficient $(c-d)/2\ne0$. This proves the exact local certificate at every depth. The first-hit formula follows by unfolding the weight recursion. Adding the identity $z$ cannot cancel a positive pole.

Finally, pass to the canonical reduced pair $(A',B')$ using RatFunc normalization. The raw identity remains valid for $(A',B')$ by cross multiplication and cancellation of the nonzero raw denominator. For $m>0$, evaluation at $a$ forces $B'(a)=0$ and coprimality forces $A'(a)\ne0$. Taking root multiplicities in the local identity gives precisely $\operatorname{ord}_a B'=m$. For $m=0$, simultaneous vanishing of the reduced numerator and denominator would contradict coprimality; hence $B'(a)\ne0$. This proves exact reduced multiplicity, with no analytic assumptions about the critical point beyond $c\ne0$.

In particular the critical point itself carries pole multiplicity $2^n-1$ at approximation depth $n$. All other poles are exactly first-hit precritical points of depths $r<n$, with the formula above. The obstruction is now physical as well as algebraic: an exterior deformation can approximate the wrong parameter to high accuracy, while concentrating singularities on the precritical dynamics. A tower comparison that controls extension across these points could exclude this particular deception mechanism. It has **not** been proved that every approximate rational alias has this pole distribution, or that a protected tower necessarily supplies such extension control.

Lean: ClockPrecriticalPoles.lean, including local_comp_regular_point, local_comp_critical, combine_identity, combine_inherited_pole, combine_squared_pole, local_pole_cascade, weight_first_hit, local_rep_reduced_order, reduced_chart_pole_cascade, reduced_pole_at_first_hit, reduced_critical_pole, reduced_no_pole_without_hit. These are new proof scripts submitted for kernel verification, not a claim of successful elaboration.



## Sixth attack: actual pole transport from bounded defects

**Verification correction:** the weighted CI on revision 4f46ab9 completed with failure, not success (run 48776536074). The original projective revision 9d67b45 remains kernel-certified. The failed run identified elaboration errors in PolynomialClockParity and ClockExteriorApproximation; the present revision repairs those reported errors. The dependent polynomial/rational/compactification/cascade modules were not thereby certified. New work below is independent of those modules, importing only the previously checked QuadraticEscape and its Mathlib dependencies.

### Universal pole-set law

Let $c$ have bounded critical orbit, i.e. $g_c(0)=0$, using the archive's actual escape function $g_c$. Let $R_j=A_j/B_j$ be arbitrary reduced complex rational maps, $B_j\ne0$, and assume no finite pole in $K_c=\{g_c=0\}$ at any clock. For each edge require merely that the ordinary-value defect
$$
e_j(z)=R_{j+1}(z^2+c)-R_j(z)^2-d
$$
is locally bounded at each escaping point on regular points (where both denominators in the expression are nonzero). The local bound may depend on the edge and point, and need not be small. No exact transition equality is assumed.

Let $S_j$ be the set of **distinct finite poles**, without multiplicity. Then
$$
\boxed{S_j=f_c^{-1}(S_{j+1}),\qquad |S_0|=2^L|S_L|.}
$$
For the first assertion, cross multiply by $B_j(z)^2 B_{j+1}(f_c(z))$. The raw cross numerator is continuous. Near a candidate pole in the escaping basin the ordinary local error bound gives the cross numerator bound by the product of the denominator norms times a finite constant. At the pole that product vanishes. The bound passes to the point along regular escaping points: the basin is open by continuity of the actual escape function, and the exceptional polynomial zero sets are finite. In Lean an explicit injective sequence $a+1/(n+1)$ tends to $a$ and eventually avoids each finite root set. If the source is a pole, coprimality gives $A_j(a)\ne0$, so the vanishing cross numerator forces $B_{j+1}(f_c(a))=0$. Conversely if the target is a pole, its numerator is nonzero and the same argument forces the source denominator to vanish. For filled points both denominators are nonzero by the assumed protection and $g_c(f_c(z))=2g_c(z)$.

The critical value $c$ belongs to $K_c$, so is not a target pole. Each target pole has two distinct square-root preimages; each lies in the escaping basin. The exact pullback law therefore gives a bijection between the signed inverse population of the target pole set and the source pole set. This gives the count at each edge and hence the full exponential law. It is a count of *distinct physical points*, not a denominator multiplicity or a degree estimate masquerading as a count.

If $\deg B_0<2^L$, then $S_L$ is empty, and every pole set is empty. In particular a stationary chart used twice has $|S|=2|S|$, hence no finite poles, without a degree budget. Over the complex field a nonzero polynomial with no roots is constant. If every chart is normalized at infinity by $R_j(z)=z+O(1/z)$ (implemented as $A_j=XB_j+U_j$ with $U_j=0$ or $\deg U_j<\deg B_j$), a pole-free chart is the identity. Thus the subthreshold chain satisfies
$$
\|c-d\|\le E
$$
whenever the first ordinary residual has norm at most $E$ at even one point. Stationary normalized comparisons satisfy the exact residual $c-d$. This endpoint needs only local boundedness of the defects near potential singularities, not uniform smallness on the entire exterior. The normalization is essential; without it arbitrary polynomial frames remain.

Lean: ClockBasinPoleBudget.lean, particularly cross_zero_at_escape_pole, pole_pullback, pole_count_double, pole_count_chain, subthreshold_pole_free, normalized_budget_error, stationary_error. The entire theorem is about actual quadratic maps, the actual escape-zero set, and reduced rational charts; there is no assumption about MLC. No protected-tower realization or ledger promotion is asserted. The new module is independent of the earlier unverified polynomial-clock extensions.



## Seventh attack: defect-pole charge and robust exponential rigidity

This step allows failure of local boundedness rather than requiring that every defect singularity cancel. Use the same reduced charts and $c$ with bounded critical orbit. Let
$$
D_j=\operatorname{Poles}\bigl(R_{j+1}\circ f_c-R_j^2-d\bigr)
$$
be the **distinct poles of the canonically reduced rational defect**, not the zeros of its raw common denominator. Define $a_j=|S_j|$ and $b_j=|D_j|$.

### Exact charge at mismatches

The two ordinary pole sets can differ, but
$$
\boxed{S_j\,\triangle\,f_c^{-1}(S_{j+1})\ \subseteq D_j.}
$$
Indeed, at a source-only pole the cross numerator is nonzero (the source numerator and the target denominator are nonzero); the common raw denominator vanishes. The identity between the raw and canonically reduced fractions forces the reduced defect denominator to vanish there. The target-only case is symmetric. This is algebraic, and counts *real* residual poles after cancellation. The canonical RatFunc numerator/denominator supply the certificate. At regular points the represented rational defect equals the ordinary-value error.

Since $R_{j+1}$ has no pole on $K_c$, each target pole has exactly two distinct preimages. Thus
$$
|a_j-2a_{j+1}|\le b_j,
\qquad
a_0+\sum_{j=0}^{L-1}2^j b_j\ge 2^L a_L.
$$
The second inequality is the telescoping consequence of $2a_{j+1}\le a_j+b_j$. In particular a stationary rational chart which is pole-free on the filled set has at least as many distinct actual defect poles as chart poles. This is independent of how tiny its ordinary errors may be far outside the filled set. It also explains why the stationary exterior approximants must violate the principal-part condition whenever they have poles.

### A genuinely tolerant rigidity endpoint

A simple exact relative budget is
$$
2b_j\le a_{j+1}.
$$
It permits a nonzero population of defect poles, including unmatched branches; it is not an exact semiconjugacy or zero-residual premise. It gives $3a_{j+1}\le2a_j$, hence $3^L a_L\le2^L a_0$. Suppose all charts are pole-free on $K_c$, normalized at infinity as in Section VI, and
$$
2^L\deg B_0<3^L.
$$
Then $a_L=0$. The relative charge bound forces $b_{L-1}=0$ and the reverse pole inequality gives $a_{L-1}=0$. Iterate backwards to conclude all charts are identity maps. Therefore one residual observation of norm at most $\varepsilon$ gives $|c-d|\le\varepsilon$. This is a varying-horizon approximation criterion with base $3/2$, not an appeal to a fixed-degree compact limit. More generally a real fraction $0\le\theta<1$ with $b_j\le\theta a_{j+1}$ yields growth factor $2-\theta$ by the identical written argument. The registered Lean theorem instantiates the explicit half-charge criterion using integer inequalities.

### Actual MLC endpoint

Define ChargedCompare by requiring, for every positive tolerance, a finite (possibly tolerance-dependent) normalized rational chain as above and one residual observation of norm at most the tolerance. Then $c=d$ by the norm estimate. For a continuous monotone quotient of the actual compact Mandelbrot locus onto a locally connected Hausdorff space, if each parameter in a selected fiber has such a comparison with the selected parameter, that fiber is a singleton, and the existing monotone-fiber topology gives a connected relative open neighborhood basis.

This is a new alternative interface to test against the protected tower: bound the population of actual singularities of the comparison defects relative to the target pole population. It does not assume that the desired charts exist, that the tower already controls those singularities, or that a small ordinary-value exterior residual supplies a small pole charge. The latter is false in general. The relative charge assumption is substantive. No H4 or MLC promotion is claimed.

Lean: ClockChargedPoleTransport.lean, including mismatch_subset_defects, charged_pole_counts, stationary_defect_pole_cost, charged_chain, half_charge_chain, half_charge_rigidity, charged_compare_rigid, charged_connected_basis. New code submitted for kernel verification, not a statement of successful elaboration.



## Eighth attack: pole relocation — protection of K alone is not sufficient

The previous exact cascade was special to the singular seed zero. For $|c|,|d|\le3$ and $|a|\le1$, move the seed:
$$
v_0=0,\qquad v_{n+1}(z)=\frac{c-d+v_n(f_c(z))-v_n(z)^2}{2(z-a)},\qquad G_{n,a}(z)=z+v_n(z).
$$
On $|z|\ge8$, the new denominator norm is at least 14, so $|v_n|\le1$ by the same numerator bound of 8. Let $u_n$ be the unshifted approximation and $\Delta_n=v_n-u_n$. Subtracting the two recurrences gives
$$
2(z-a)\Delta_{n+1}(z)=\Delta_n(f_c(z))-(v_n(z)+u_n(z))\Delta_n(z)+2a u_{n+1}(z).
$$
Induction gives $|\Delta_n|\le|a|$, since the right side is bounded by $5|a|$ and the denominator is at least 14. In fact $|2z\Delta_n|\le7|a|$ by adding $2a\Delta_n$ to the left-hand identity; this scaled estimate controls the entire unbounded exterior. Subtracting the ordinary residuals gives
$$
|G_{n,a}(f_c(z))-f_d(G_{n,a}(z))|
 \le 8(3/16)^n+10|a|.
$$
The exterior anchor $|G_{n,a}(12)-G_{n,a}(8)|\ge2$ survives. The same raw degree argument bounds numerator and denominator of $G_{n,a}$ by $4^n$: only the factor $X$ in the recursion's denominator is replaced by $X-a$. In the raw pair the denominator is nonzero at every point whose forward orbit avoids $a$. This is an exact induction, using forward invariance of the avoidance predicate. If $g_c(a)>0$, all points of $K_c$ avoid $a$, because $g_c(f_c^k(z))=2^k g_c(z)$. Thus the rational charts are pole-free **on the entire actual filled Julia set**, and each chart is holomorphic on some neighborhood of it, not just at finitely many precritical marks.

For every source whose critical point admits arbitrarily close escaping points, take such seeds $a_n$ with $|a_n|\le(3/16)^n/8$. For an explicit actual source $c=-2$ the verified filled-segment theorem gives escaping seeds $a_n=i(3/16)^n/8$. The uniform bound becomes at most $(8+10/8)(3/16)^n$, so the growing-horizon construction of Section IV still works (change the constant). The source can be fixed at $-2$ and the target at $-1$, which are distinct actual bounded-critical-orbit parameters. This refutes the proposed inference from individually pole-free neighborhoods of the whole filled Julia set, noncollapsed exterior anchors, subthreshold degree, and vanishing exterior ordinary-value errors. It does not refute the local-bounded-defect or relative defect-pole charge criteria in Sections VI–VII.

The missing geometry is a **uniform control on the escaping side**, including the singularities of the residual itself. There is no claim that the shifted rational charts form a locally bounded family at the critical point or in a common collar. Indeed, for $c=-2,d=-1$ and $0<|a|\le1/8$, the two orbit points $\pm2$ obey $|v_n(\pm2)|\le1$ (denominator norm at least $15/4$, numerator at most 3). At zero $|v_1(0)|=1/(2|a|)\ge4$. If $x=|v_n(0)|\ge4$, the next numerator norm is at least $x^2-2\ge x$ and the denominator has norm $2|a|\le1/4$. Hence $|v_{n+1}(0)|\ge x$. For the stated seeds the critical values of the approximating charts are unbounded despite being finite at every depth. The shifted exterior, degree, filled-set pole avoidance, imaginary-seed escape, and explicit critical-value growth statements now have Lean proof scripts in ClockPoleRelocation.lean. The combined relocated_witness theorem states the actual explicit family, and relocated_critical_blowup states the growth estimate. These are submitted for kernel verification, not represented as kernel-accepted.

### Independent tests and verification boundary

Re-ran the prior 1,050 exterior residual/delta and rational-pair checks and 24 reduced pole-divisor cases successfully. New independent Gaussian-rational regression checked 196 reduced rational chart-pair mismatch inclusions, 10 exact binary chain edges, 14 shifted exterior residual cases, and two complete relocated reduced divisors (through depth 2), including exact critical blowup. At the actual source $-2$, the shifted example has 1 and 3 distinct chart poles at depths 1 and 2, and 3 and 7 distinct reduced defect poles respectively. Both denominators have no real roots. Higher-degree Gaussian-rational gcd tests were too slow in the local runtime and were not counted. These are exact finite tests, not a proof over the complex field or kernel validation.

The new Lean modules import actual archive dynamics or the preceding algebraic modules, and all declarations are registered. The preceding projective result remains certified; later weighted verification is still outstanding. No main branch, claim ledger, or workflow change. The new conditional endpoint is not presented as a proof of H4: constructing normalized rational comparisons with a sufficiently small actual defect-pole population from the existing controlled towers is the remaining analytic realization problem.
