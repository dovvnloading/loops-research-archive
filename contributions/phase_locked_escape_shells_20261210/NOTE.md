---
ledger: MLC
result: partial
ai: OpenAI GPT-6.2 (construction, written proof, formalization source, adversarial checks)
human_review: none
---

<a id="phase-locked-escape-shells-20261210"></a>

# Phase-locked escape shells: an exact algebraic collision invariant for MLC

## Claim

For the actual quadratic Mandelbrot set, the maximum diameter of a parameter prime-end impression equals the decreasing limit of a cross-scale phase-collision profile defined entirely from finite critical-orbit polynomials and their correctly normalized root sheets. In particular MLC is equivalent to the vanishing of that profile. Every finite pair test is decidable by real algebraic geometry. Forgetting the root sheet produces a false angular collision of separation greater than 9/4 at **every positive depth**. This is a new route in this packet, not a resolution of the conjecture or a claim of historical priority.

This is independent of the active persistent parameter joins PR #352, the marked-width gates, the spectral Fejér approach and the capacity-increment route. It does not claim the same specific task as #352; MLC is the umbrella ledger row.

## Evidence

### 1. Physical escape shells

Use the critical-value clock \(P_0(c)=c,\ P_{n+1}=P_n^2+c\), so \(d_n=2^n\) is the degree and each polynomial is monic. Every zero belongs to M, since it makes the critical orbit periodic. Write \(E_n=\{4\le |P_n|\le20\}\).

If \(|P_n|\ge4\), then \(|c|\le |P_n|\): this is immediate for \(|c|\le4\); for \(|c|>4\), start at \(P_0=c\) and use \(|z^2+c|\ge |z|^2-|c|\ge3|z|\) whenever \(|z|\ge4,\ |z|\ge|c|\). These inequalities propagate. In particular every shell point escapes, \(|c|\le20\), and \(|c/P_n^2|\le1/4\).

Every escaping \(c\) with \(|c|\le4\) belongs to at least one shell: at its first radius-four crossing the previous value, if any, has modulus less than four, so the new value has modulus at most twenty. If a sequence of exterior parameters approaches M, its first crossing times tend to infinity: every finite critical-value iterate is bounded by two on M, and is continuous. Conversely shell parameters with n tending to infinity have potential tending to zero, as proved next.

### 2. Global phase synchronization: the logarithm, not just its real part

Let \(\Phi:\widehat{\mathbb C}\setminus M\to\{|w|>1\}\cup\{\infty\}\) denote the classical normalized parameter Böttcher uniformization, \(\Phi(c)/c\to1\). For each n the normalized holomorphic \(d_n\)-th root \(Q_n=P_n^{1/d_n}\) exists on the exterior of M: the roots of \(P_n\) all lie in the connected set M, so every closed exterior loop has the same winding index about each root. The winding of \(P_n\) is therefore divisible by \(d_n\). The root lifting criterion and normalization at infinity give existence and uniqueness. We use no branch crossing inside M.

On the exterior region \(|P_n|>3\), \(Q_n\) is proper onto \(\{|w|>3^{1/d_n}\}\) including infinity: this follows from \(|Q_n|^{d_n}=|P_n|\), polynomial growth, and the fact that M lies in \(|P_n|\le2\). This region is connected: a bounded component of \(\{|P_n|>3\}\) would contradict the maximum modulus principle. At infinity \(Q_n\) has local degree one; it has no other poles. A proper nonconstant holomorphic map has constant degree counting multiplicities, so its degree is one. Thus \(Q_n\) is a conformal bijection on that region. The same argument works for radius four, or any radius greater than two. In particular the shell is an annulus, and its normalized unit-phase graph is connected.

On \(|P_n|\ge4\) use the principal logarithm of \(1+c/P_j^2\), j≥n, whose argument is in the disk of radius 1/4 about 1. The normalized-root identity
\[
 Q_{j+1}=Q_j\exp\big(2^{-j-1}\operatorname{Log}(1+c/P_j^2)\big)
\]
holds near infinity by the power identity and normalization, hence on the connected open exterior of the radius-four lemniscate and by continuity on its boundary. Since the normalized roots tend to \(\Phi\) (the classical critical-value orbit representation), we obtain the exact lift
\[
 \Phi(c)=Q_n(c)e^{L_n(c)},\qquad
 L_n(c)=\sum_{j=n}^{\infty}2^{-j-1}\operatorname{Log}(1+c/P_j(c)^2).
\]
The elementary logarithm series (or Mathlib's norm_log_one_add_half_le_self) gives \(|\operatorname{Log}(1+z)|\le3|z|/2\) for \(|z|\le1/2\). Thus the actual complex error is
\[
 |L_n|\le (3/8)2^{-n}.
\]
With \(u_n=Q_n/|Q_n|,\ v=\Phi/|\Phi|\), and \(G=\log|\Phi|\), this gives on E_n
\[
 |u_n-v|\le(3/8)2^{-n},\quad
 (\log4-3/8)2^{-n}\le G\le(\log20+3/8)2^{-n}.
\]
Indeed the phase factor is \(e^{i\operatorname{Im} L_n}\), and the chord length is at most the magnitude of the real argument. Both bounds are uniform over the physical shell; no assumption of MLC, landing, or hyperbolicity is made. The lower potential bound is positive. For each fixed N, an exterior parameter with sufficiently small positive potential has \(|c|\le4\) (otherwise use \(|P_0|\ge4\) and the preceding log estimate); if its first shell index is n<N, its potential is at least \((\log4-3/8)2^{-N}\). Consequently the first-escape shells give a cofinal cover of the entire near-boundary exterior, with uniformly vanishing angular error.

### 3. Exact algebraic phase graph; no transcendental branch oracle

Let \(\mathcal R_n=\{(u,c): |u|=1,\ \exists r\in[4,20],\ P_n(c)=r u^{d_n}\}\). In real and imaginary coordinates this is a compact semialgebraic set with rational coefficients (the radius variable is uniquely determined). It consists of \(d_n\) disjoint graphs over E_n: \(u=\zeta Q_n(c)/|Q_n(c)|\) for \(\zeta^{d_n}=1\). Each graph is connected, as E_n is connected, and the finite graphs are compact and disjoint, hence they are exactly the connected components.

There is exactly one positive real \(a_n\) with \(P_n(a_n)=4\): the real recursion is strictly increasing for positive parameters, starts at zero, and diverges. The positive root branch is fixed by \(Q_n(c)>0\) along the positive escaping real axis, by normalization and continuity. Hence the desired graph \(\Gamma_n\) is exactly the semialgebraic connected component of \(\mathcal R_n\) containing \((1,a_n)\). It can be selected by an exact real-algebraic connected-component algorithm, e.g. sign-invariant cylindrical algebraic decomposition with adjacency/roadmap connectivity; no numerical root ordering is presumed. The anchor is specified by real polynomial equations and strict positivity, not an approximate coordinate.

For n,m≥0 and rational δ>0, define the finite test
\[
 C_{n,m}(\delta)=\max\{|c-d|:(u,c)\in\Gamma_n,(v,d)\in\Gamma_m,\ |u-v|\le\delta\}.
\]
This maximum exists by compactness; the feasible set is nonempty since both graphs contain a phase-one point. Comparisons to rational thresholds are decidable by real-closed-field quantifier elimination with the exact component descriptions. Squaring the nonnegative distances uses only polynomials. The description is finite, not claimed computationally efficient. An implementation of general CAD/roadmaps is not supplied here.

### 4. The cross-scale invariant and its exact limiting value

For each positive integer N set
\[
 D_N=\sup_{n,m\ge N} C_{n,m}(2^{-N}).
\]
Then \(0\le D_{N+1}\le D_N\le40\). For a phase \(u\in S^1\), define the physical impression
\[
 I(u)=\{ \lim_j c_j:\ c_j\notin M,\ \Phi(c_j)\to u\}.
\]
This is the full prime-end impression (all exterior approaches, not just the radial ray); the external uniformization identifies the circle with the prime-end boundary. It is also exactly the shell cluster set: \(x\in I(u)\) iff for every η>0 and N there are n≥N, (v,c)∈Γ_n with \(|v-u|<η,\ |c-x|<η\). In one direction choose first crossing times for an approaching sequence; in the other choose η→0 and N→∞, then apply the uniform complex synchronization bounds. This pointwise assertion does not identify distinct ideal points.

**Collision theorem.**
\[
 \lim_{N\to\infty}D_N=\max_{u\in S^1}\operatorname{diam} I(u).
\]
Proof of lower bound: for x,y∈I(u), choose shell sequences converging to x,y with phases converging to the same u and indices tending to infinity. For each fixed N their phase distance is eventually at most \(2^{-N}\), so \(|x-y|\le D_N\). Take suprema and the limit. For the upper bound, write \(D=\inf_N D_N\). For each N choose n,m≥N and feasible pairs with physical separation at least \(D_N-1/N\); supremum attainment over the infinite index set is not assumed. Extract a subsequence in the compact product \(S^1\times S^1\times\overline{B(0,20)}^2\). Its limiting phases agree because \(2^{-N}\to0\); by the phase and height bounds its two physical limits lie in that same impression. Their distance is D, using continuity of distance and the upper bound \(D_N\) for the chosen pairs. This also proves the maximum over phases is attained. The proof tolerates non-singleton impressions, with no exchange of an unproved infinite supremum and a finite maximum.

Carathéodory boundary correspondence for the full connected compact M now gives
\[
 \boxed{\mathrm{MLC}\ \Longleftrightarrow\ \lim_N D_N=0.}
\]
Equivalently the boundary map extends continuously exactly when every impression is singleton. Directly: the collar Cauchy criterion holds iff all shell tail pairs with sufficiently close phases are close physically; uniform convergence of the inverse uniformization at height zero and continuity follow by completeness and the triangle inequality. For a full continuum, local connectivity of its boundary and of the full continuum are equivalent in this setting (the usual MLC formulation). No injectivity of the boundary extension is asserted.

An exact arithmetical form is \(\forall k\ge1\ \exists N\ge1\ \forall n,m\ge N:\ C_{n,m}(2^{-N})<2^{-k}\). If this holds, D_N≤2^{-k}; if D_N→0 choose strict slack. Finite positive collision values are **not** a refutation of MLC. Nonzero asymptotic D is the missing theorem. The Pi^0_3 upper description is not a decision algorithm. This is a spatial and phase-resolved alternative to the archive's earlier Fourier Pi^0_3 criterion.

### 5. Adversarial control: raw phase is catastrophically wrong at every depth

For n≥1, \(P_n(1/4)\in[0,1/2]\) by induction, \(P_n(4)\ge4\), \(P_n(-2)=2\), and \(P_n(-4)\ge4\). By the intermediate value theorem there are \(a>1/4\) and \(b<-2\) with \(P_n(a)=P_n(b)=4\). Thus the raw relation contains both (1,a) and (1,b), and \(|a-b|>9/4\) at every n≥1. On the normalized sheet their phases are +1 and -1 respectively: real coefficients and uniqueness of the root imply conjugation symmetry, and its sign on each exterior real half-line is fixed by infinity. This also proves directly that comparing \(P_n/|P_n|\), or accepting all algebraic roots, generates a false collision floor even at infinite depths. The selected component is load-bearing, not a cosmetic label.

Other failed shortcuts:
- A finite cutoff in the indices cannot replace the universal tail. Finite tests provide lower witnesses to D_N, never upper bounds on all future depths.
- Euclidean closeness to M alone does not control the angular label. The complex logarithm estimate, rather than a scalar escape-rate estimate, is required.
- A fixed pair of landed rays or a radial cluster set is not a full prime-end impression. Both quantifiers over angles and heights are essential.
- Positive shell separation at one depth may be ordinary finite approximation error. Only a persistent cross-scale collision yields a non-singleton impression.
- Phase-one graphs may have multiple parameter values at different radii. The graph is single-valued over c, not over u; no false uniqueness claim is made.

### 6. Formalization and exact regression

`formalization/weighted/PhaseLockedEscapeShells.lean` contains Lean declarations for:
- actual escape-shell growth, the quarter bound on the actual correction, the finite complex-log telescope, its Cauchy convergence and limit bound;
- actual first-shell coverage, escape, and the all-depth raw alias via the real intermediate value theorem;
- abstract exact transport of the collar Cauchy criterion and individual impression membership under separately stated shadow/cofinal-cover hypotheses; the pairwise limiting separation bound;
- `persistent_collision_iff_impression`: on compact metric angular and physical spaces, persistent pairs with angle separation ≤ 2⁻ᴺ and physical separation ≥ R − 2⁻ᴺ exist at every depth cutoff N iff two points in one shell impression have separation ≥ R. This is the compactness core of the exact quantitative invariant, with explicit threshold slack; instantiation on the normalized algebraic phase graphs remains written.

The global analytic normalized-root construction, semialgebraic component selection, the passage from the abstract threshold theorem to the supremum identity, and application of Carathéodory remain written analytic mathematics, not claimed kernel-checked. The Lean relational hypotheses are discharged in the written proof for the specified physical shells, not silently assumed as a proof of MLC. No local Lean executable is available; the source is a candidate until the pinned-toolchain CI succeeds. The packet is submitted as a draft; no status promotion is requested.

Run `python -B contributions/phase_locked_escape_shells_20261210/check_exact.py` for the independent Gaussian-rational finite escape/alias regressions. The finite test is not an infinite proof.

## Dependencies

- MLC (open, the umbrella target). No open marked-width or renormalization premise is used in the equivalence.
- Existing `QuadraticEscape.lean` and `QuadraticExtremalMultiplier.lean`: critical-value escape definition, orbit norm estimates, and normalized dyadic weight.
- Douady and Hubbard, parameter uniformization and connectedness of M, as in M. Lyubich, *Dynamics of quadratic polynomials I–II*, Acta Math. 178 (1997), §2, formula (2.2), and his *Dynamics of quadratic polynomials* lecture notes, Theorem 1.19, §4.3: https://www.math.stonybrook.edu/~mlyubich/papers/acta.pdf and https://www.math.stonybrook.edu/~mlyubich/Archive/Selected/lectures.pdf (use the degree \(2^n\) with critical-value clock, not the critical-point clock).
- Carathéodory boundary extension theorem for simply connected domains; see Ch. 2 in C. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992. Standard proper-map degree and covering-space root lifting criteria.
- S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer, 2006, algorithms for semialgebraic connected components and quantifier elimination (exact finite decidability only). No complexity or practical runtime assertion.

## Boundary

No proof/refutation of MLC, no new verified MLC parameter class, no proof of vanishing D_N, no uniform all-depth estimate, no ledger promotion. The equality describes exactly what remains to be shown, and produces actual finite test objects and a sound interpretation of persistent failures. External priority for this precise collision invariant and phase-graph construction has not been established; normalized-root approximation and polynomial escape lemniscates are classical. No full Lean formalization of the analytic and topological bridge is claimed. The source route is METADATA, not a promotion of a physical bridge. Full weighted Lean and contribution checks are pending; human review is absent.

## Attribution

The underlying Mandelbrot uniformization is Douady–Hubbard's, the critical-orbit approximation and escape lemniscates are classical, and Carathéodory's theorem supplies the boundary endgame. The archive's spectral route, parameter-capacity route, and existing physical escape estimates are acknowledged. The contribution here is the finite normalized semialgebraic phase selection, the two-sided collision/impression invariant, and the all-depth adversarial control. The user requested an independent direction rather than pursuit of existing candidates.


## II. Single-clock upgrade: harmonic localization and extremal synchronization

This section strengthens the cross-scale theorem rather than restating it.
Only the inner contour \(|P_n|=4\) is needed. Put \(R_n=4^{1/d_n}\),
let \(\psi_n\) be the inverse of \(Q_n\) on the exterior of the
radius-three lemniscate (Section 2), and use the inverted unit coordinate
\(z=R_n/Q_n(c)\). Define
\[
 g_n(z)=\psi_n(R_n/z)-R_n/z,\qquad
 F_n(z)=g_n(z)+R_n\bar z .
\]
Here \(g_n(0)\) is defined by removal of the pole: the normalization
\(Q_n(c)/c\to1\) makes the Laurent coefficient of the pole exactly \(R_n\).
The inverse extends to \(|w|>3^{1/d_n}\), hence \(g_n\) is holomorphic on
an open disk strictly larger than the closed unit disk. On \(|z|=1\),
\(F_n(z)=\psi_n(R_n/z)\). Thus the rim is the **actual** algebraic inner
contour with the conjugate normalized phase. Its physical norm is at
most four, by parameter_le_at_escape. Do not apply the disk maximum
principle directly to \(\psi_n(R_n/z)\): it has a pole at zero.

### A. A quantitative harmonic barrier

Let \(f\) be holomorphic in the unit disk and continuous on its closure,
with \(\Re f\le B\) on the rim. Let \(|u|=1,\delta>0\), and suppose
\(\Re f(v)\le s\) on the rim window \(|v-u|<\delta\).
For any \(K\ge0\) with \(B\le s+K\delta^2/2\), one has
\[
 \Re f(z)\le s+K(1-\Re(z\bar u)),\quad |z|<1. \tag{II.1}
\]
Indeed \(|v-u|^2=2(1-\Re(v\bar u))\) on the circle, so the
right-hand side dominates \(\Re f(v)\) everywhere on the rim,
including the complementary closed window. Apply the maximum modulus
principle to \(\exp(f(z)-s-K(1-z\bar u))\).
Also \(1-\Re(z\bar u)=\Re((u-z)\bar u)\le |z-u|\).

For any unit direction \(\lambda\), the real-valued projection
\(\Re(\lambda F_n(z))\) is the real part of the holomorphic function
\[
 T_{n,\lambda}(z)=\lambda g_n(z)+R_n\bar\lambda z .
\]
The conjugation in the last term is essential. The global rim bound
is \(B=4\); for an actual rim support \(s\in[-4,4]\), the universal
choice \(K=16/\delta^2\) works. Thus II.1 is an explicit finite
bound for *interior* directional values in terms of a local rim maximum.

### B. The missing synchronization mechanism

Fix a full prime-end impression \(I(U)\), \(U\) on the unit circle,
and \(x\in I(U)\). For each small \(\eta>0\), choose one actual
exterior parameter \(c\) with \(c\) close to \(x\) and \(\Phi(c)\)
close to \(U\). Such a choice is the defining cluster property of
the full impression, not a radial landing hypothesis. Keep this
\(c\) fixed while \(n\to\infty\). It eventually belongs to
\(|P_n|>4\), and the normalized-root formula gives
\(Q_n(c)\to\Phi(c)\), \(R_n\to1\). Consequently
\[
 z_n=R_n/Q_n(c)\to 1/\Phi(c),\qquad
 F_n(z_n)=c-Q_n(c)+R_n^2/\overline{Q_n(c)}
 \longrightarrow c-\Phi(c)+1/\overline{\Phi(c)}.
\]
As \(\Phi(c)\to U\), the last two terms cancel in the limit;
\(1/\Phi(c)\to\bar U\). Therefore for every \(\eta>0\), there
exists \(N\) such that **every** \(n\ge N\) has an interior
observation \(z_n\) with
\[
 |z_n-\bar U|<\eta,\quad |z_n|<1,\quad |F_n(z_n)-x|<\eta. \tag{II.2}
\]
The order of quantifiers is the key: choose the exterior parameter
first, then all sufficiently large depths. There is no claim that
all points of an impression are approached by rim points at all depths.

Now fix \(\delta,\epsilon>0\) and unit \(\lambda\). If the rim window
had no point with \(\Re(\lambda F_n(v))>\Re(\lambda x)-\epsilon\),
II.1 with \(s=\Re(\lambda x)-\epsilon\) would force
\[
 \Re(\lambda F_n(z_n))\le s+K|z_n-\bar U|.
\]
Choose \(\eta>0\) with \((K+1)\eta<\epsilon\), taking \(K\)
depending only on \(B,s,\delta\), not on \(n\). This contradicts
II.2 for every sufficiently large \(n\). We obtain the **eventual
directional support theorem**:
\[
 \forall x\in I(U),\lambda\in S^1,\delta,\epsilon>0\
 \exists N\ \forall n\ge N\ \exists v\in S^1:
 \quad |v-\bar U|<\delta,\quad
 \Re(\lambda F_n(v))>\Re(\lambda x)-\epsilon. \tag{II.3}
\]
It is a lower bound on the local support at every late depth,
not just along a subsequence. Applying this to \(x,y\in I(U)\)
with opposite directions \(\lambda=\overline{x-y}/|x-y|\)
and \(-\lambda\) gives two rim observations at the **same** depth,
within \(\delta/2\) of the same inverted phase, and
\[
 |v-w|<\delta,\qquad
 |F_n(v)-F_n(w)|>|x-y|-\epsilon \tag{II.4}
\]
for every sufficiently large \(n\). The case \(x=y\) is trivial.
Conjugation preserves chord distance, so these are actual
same-depth normalized phase collisions.

### C. Exact one-clock invariant and robustness under sparse sampling

Define
\[
 B_n(\delta)=\max\{|F_n(v)-F_n(w)|:\ |v|=|w|=1,\ |v-w|\le\delta\}.
\]
Each maximum is an exact finite semialgebraic test: use the
radius-four slice of the already selected component \(\Gamma_n\).
Write \(\Delta=\max_U\operatorname{diam} I(U)\), as established
in Section 4. From II.4,
\[
 \Delta\le\liminf_{n\to\infty} B_n(\delta)\quad\text{for every fixed }\delta>0.
\]
For the reverse inequality after shrinking the windows, take
\(\delta_j\downarrow0\), \(n_j\to\infty\), and pairs attaining
\(B_{n_j}(\delta_j)\). Extract a subsequence of both phases and
both physical points in the compact product. The two limiting phases
coincide. The uniform shell height and angle estimates in Section 2
place both limiting physical points in the same full impression.
Thus every such diagonal sequence satisfies
\(\limsup_j B_{n_j}(\delta_j)\le\Delta\).
It follows (using an appropriate diagonal choice if a limsup
were larger) that
\[
 \boxed{\Delta=\lim_{\delta\downarrow0}\liminf_n B_n(\delta)
              =\lim_{\delta\downarrow0}\limsup_n B_n(\delta).} \tag{II.5}
\]
The same equality holds along **any** unbounded subsequence of
depths (strictly increasing indices). In particular non-MLC
forces a persistent positive same-depth collision floor at every fixed
angular resolution, even under arbitrary sparse sampling of contours.

Equivalently, MLC iff
\[
 \forall k\ge1\ \exists j\ge1\ \exists N\
       \forall n\ge N:\ B_n(2^{-j})<2^{-k}.
\]
This still has an infinite tail quantifier. It is not a finite
certificate of MLC at one particular depth. It removes one unbounded
depth variable from each exact pair test and allows sparse sampling
without loss of the asymptotic obstruction.

A stronger geometric interpretation: at any fixed \(U\), for an arbitrary
subsequence whose compact rim graphs converge in Hausdorff distance,
let \(J(U)\) be the fiber of the limiting graph at phase \(U\).
The phase/height bounds give \(J(U)\subset I(U)\). II.3 gives
\(\max_{J(U)}\Re(\lambda p)=\max_{I(U)}\Re(\lambda p)\) for every unit
direction (choose successively smaller windows and errors on the
subsequence; compactness supplies the limit). By finite-dimensional
convex separation, their closed convex hulls agree. In particular the
diameter agrees, and exposed points of the impression's convex hull
are necessarily retained. This does **not** claim the nonconvex fibers
themselves agree. It explains exactly what harmonic localization recovers.

### D. Formalization and adversarial boundary

The Lean addition to PhaseLockedEscapeShells.lean contains
real_part_maximum, unit_chord_sq, anchor_defect_le,
localized_support_barrier, eventual_rim_support,
harmonicFill, supportTest, support_test_re, support_test_analytic,
InteriorApproach, directional_rim_support,
synchronized_directional_collision, exists_separating_unit, and
synchronized_euclidean_collision. It proves II.1 and the two-point
eventual same-depth theorem with the precise analytic fill and
InteriorApproach hypothesis, using Mathlib's genuine maximum modulus
principle (Mathlib/Analysis/Complex/AbsMax.lean). The actual polynomial
root/inverse construction and the verification II.2 of the
InteriorApproach premise, the limiting compact-product argument II.5,
and the convex-hull interpretation remain written analytic arguments.
The new Lean code must pass CI before it is called kernel-verified.

Do not replace the fixed angular window followed by the depth limit
with an arbitrary shrinking diagonal window. For each individual
analytic contour, continuity alone permits a tiny enough positive
window with oscillation below any prescribed tolerance; choosing one
such window independently at each depth can make the diagonal
oscillation tend to zero even without establishing MLC. Also, a
single-depth finite upper bound is not a uniform future upper bound.
The local harmonic barrier recovers directional extremes, not every
point of a nonconvex impression. The physical proof uses no unproved
renormalization hypothesis and makes no claim to solve MLC or establish
historical priority.


### E. A finite certificate propagating through every later contour

The barrier gives a useful nonasymptotic dual inequality.
Let \(D=B_n(\delta)\), \(K=64/\delta^2\), fix any \(|u|=1\)
in the inverted coordinate, and take two interior points \(z,t\).
The oscillation of every unit directional projection on the rim
window of radius \(\delta/2\) is at most \(D\), since its physical
diameter is at most \(D\). Apply II.1 to its upper and lower support
bounds with the same \(K\) (global physical norm \(\le4\)).
Choose the unit direction realizing the distance of \(F_n(z)\)
and \(F_n(t)\). This proves
\[
 |F_n(z)-F_n(t)|\le D+K[(1-\Re(z\bar u))+(1-\Re(t\bar u))].
 \tag{II.6}
\]
The Lean theorem finite_rim_width_bound proves this directly by
two applications of the barrier, avoiding an assumption that a local
maximum is attained on an open window. The theorem
finite_physical_witness adds the two physical observation errors and
bounds each localization defect by the corresponding chord distance.

In particular, suppose \(c,d\) are two exterior parameters,
\(|P_N(c)|>4, |P_N(d)|>4\), and \(q=Q_N(c), q'=Q_N(d)\) are
their correctly normalized roots. Define the finite algebraic numbers
\[
 a=\frac{3}{8}\,2^{-N},\quad L=(1-a)^{-1},\quad R=4^{1/2^N},
\]
\[
 E(q)=L|q|-\frac1{L|q|},\qquad
 A(q,u)=|q^{-1}-u|+\frac{RL-1}{|q|}.
\]
For **every** \(n\ge N\) the finite log-tail bound gives
\(Q_n(c)=q e^\ell\), \(|\ell|\le a\).
The elementary power-series estimate
\(|e^{\pm\ell}-1|\le e^a-1\le L-1\) follows by bounding
\(1/k!\le1\) in the exponential series; it is valid since \(a<1\).
Also \(1\le R_n\le R\). Therefore
\[
 |F_n(R_n/Q_n(c))-c|
 =|Q_n(c)|-R_n^2/|Q_n(c)|\le E(q),
\]
\[
 |R_n/Q_n(c)-u|\le |q^{-1}-u|+(RL-1)/|q|=A(q,u).
\]
These statements hold at all later depths because escape persists.
The same applies to \(d\). Substitution in II.6 yields the **finite
all-future lower certificate**
\[
 \boxed{\forall n\ge N:\quad
 B_n(\delta)\ \ge\ |c-d|-E(q)-E(q')
              -\frac{64}{\delta^2}\,[A(q,u)+A(q',u)].} \tag{II.7}
\]
For Gaussian-rational \(c,d\), rational \(\delta>0\), and an algebraic
unit anchor \(u\), the entire right side is real algebraic; it can be
certified with exact root selection and rational isolations. For
parameters outside the original upper shell radius, select the
normalized component on the annulus \(4\le|P_N|\le H\) with any
integer \(H\) enclosing both values. The proof of Section 3 applies
unchanged. The estimate need not be positive for arbitrary inputs.

For fixed \(\delta>0\), these certificates detect every separation
strictly below \(\Delta\): pick \(x,y\) in a common impression with
separation above the target, choose exterior approximations \(c,d\)
as close as necessary to these points with \(\Phi(c),\Phi(d)\)
as close as necessary to their common \(U\), and choose an algebraic
unit anchor as close as necessary to \(\bar U\). Gaussian-rational
exterior approximations suffice by continuity of \(\Phi\) at the
chosen exterior points. Finally take \(N\) large; the errors converge
to those from \(\Phi(c),\Phi(d)\), which can be made arbitrarily small.
Thus for every fixed \(\delta>0\) and \(0\le b<\Delta\), there is
one finite algebraic certificate forcing \(B_n(\delta)>b\)
for every \(n\ge N\). This is stronger than an isolated finite
collision and does not depend on a rate of convergence of the
unknown boundary function.

The converse at a fixed \(\delta\) is false: even a locally connected
set can have nonzero oscillation over a positive angular interval.
The asymptotic obstruction requires certificates at arbitrarily small
fixed windows, with a common positive lower bound. II.7 is a
one-sided lower certificate, **not** a finite upper certificate
or a proof/refutation of MLC. The direct finite harmonic inequalities
are Lean declarations; the application of the normalized-root identity,
geometric-series exponential majorant and physical algebraic root
selection in II.7 is a written argument.


### F. A parabolic stress test: an unconditional inverse-log-squared floor

There is an explicit obstruction to any power-law shrinking target for
the new single-contour profile, independent of the truth of MLC. This
complements the earlier archive's spectral inverse-log obstructions
but uses a different mechanism: real parabolic orbit delay, algebraic
root bounds, and the harmonic finite-width inequality, not a published
sequence of landing angles or Laurent-area estimates.

For any integer \(m\ge1\), put \(e=1/(16m^2)\) and choose the actual
real parameters
\[
 c=1/4+e,\qquad d=1/4+2e.
\]
For each \(p\in[c,d]\) and \(0\le j\le m\),
\[
 0\le P_j(p)\le 1/2+3je.
\]
This follows by induction: \(P_0=p\le1/2\); the upper comparison at
the next step is
\[
 (1/2+3je)^2+p\le1/2+3je+9j^2e^2+2e
 \le1/2+3(j+1)e
\]
because \(9m^2e\le1\). In particular \(P_m(p)\le1\).
All these parameters escape, since
\[
 P_{j+1}(p)-P_j(p)=(P_j(p)-1/2)^2+p-1/4\ge e.
\]
For every \(n\ge64m^2\), \(P_n(p)\ge p+ne>4\).
The threshold is deliberately coarse and explicit.

After time \(m\), put \(M_j=\max(1,P_{m+j}(p))\). Since \(p\le1\),
\(M_{j+1}\le2M_j^2\), hence
\(2M_j\le2^{2^j}\). For \(n=m+j\) the positive normalized real root
\(q=Q_n(p)\) has \(q^{2^n}=P_n(p)\le2^{2^j}\).
Bernoulli gives \((1+2^{-m})^{2^m}\ge2\), so
\[
 1\le q\le1+2^{-m}\quad(n\ge64m^2).
\]
These estimates require no floating-point iteration to astronomical
polynomial degrees. The positive-real branch is fixed by the
normalization, and \(q>R_n\ge1\).

With inverted anchor \(u=1\), \(z=R_n/q\in(0,1)\).
The physical and angular fill errors are therefore bounded by
\[
 0\le q-R_n^2/q\le2\cdot2^{-m},\qquad
 0\le1-R_n/q\le2^{-m}.
\]
The first follows from \(q-R_n^2/q\le q-1/q\le2(q-1)\);
the second from \(1-R_n/q\le1-1/q\le q-1\).
Use these for both \(c,d\) in II.6. We obtain the explicit
finite-depth lower bound
\[
 B_n(\delta)\ge \frac1{16m^2}
                 -(4+128/\delta^2)2^{-m}
 \quad(n\ge64m^2). \tag{II.8}
\]

Choose \(\delta=2^{-k}\), \(m=4k+32\), \(k\ge0\).
Induction gives \(k+8\le8\cdot2^k\), so
\(m^2\le1024\cdot4^k\).
Since \(4+128\cdot4^k\le132\cdot4^k\),
\[
 32m^2(4+128\cdot4^k)2^{-m}
 \le 32\cdot1024\cdot132\cdot2^{-32}<1 .
\]
Thus the new profile has the explicit **all-late-depth parabolic floor**
\[
 \boxed{B_n(2^{-k})\ge \frac1{32(4k+32)^2}
       \quad\text{whenever }n\ge64(4k+32)^2.} \tag{II.9}
\]
In particular the limiting upper or lower single-contour profile
cannot be \(O(\delta^\alpha)\) for any \(\alpha>0\). If MLC holds,
its modulus in this particular metric must still decay slowly enough
to respect the parabolic floor. The floor tends to zero, so it is
not a positive impression diameter and is not evidence against MLC.

The new Lean declarations realP_nonneg_of_nonneg,
parabolic_bottleneck, cusp_bottleneck_unit, realP_parabolic_drift,
real_growth_after_unit, positive_real_root_budget, and
positive_real_fill_errors are the actual finite recurrence,
algebraic-root and error lemmas behind II.8. The conversion to the
global normalized root graph and the final numerical dyadic
specialization II.9 are written, not claimed as a kernel theorem.


Exact independent cusp regressions in check_exact.py cover 30 actual
rational orbit cases (195 bottleneck steps), 513 dyadic budgets, and
26,928 rational fill-error cases. These ran locally with exact
Fraction arithmetic; they are checks, not a substitute for the
universal arguments or a kernel audit.

### G. Dual certificate characterization without a contour optimization

Write \(S_N(c,d,u;\delta)\) for the finite right side of II.7.
Restrict \(c,d\) to Gaussian rationals, and \(u\) to the rational
unit circle (dense by stereographic parametrization). Define
\[
 {\cal L}(\delta)=\sup_{\substack{N,\ c,d\in\mathbb Q(i),\
 u\in S^1\cap\mathbb Q(i)\\
 |P_N(c)|,|P_N(d)|>4}}
                 \max(0,S_N(c,d,u;\delta)).
\]
By II.7, \({\cal L}(\delta)\le\liminf_n B_n(\delta)\).
The finite certificate detection argument in Section E proves
\(\Delta\le{\cal L}(\delta)\) for every fixed \(\delta>0\).
Consequently II.5 squeezes this dual profile exactly:
\[
 \boxed{\Delta=\lim_{k\to\infty}{\cal L}(2^{-k}).} \tag{II.10}
\]
This permits a characterization using *only finite two-point algebraic
lower witnesses*, no optimization of an entire contour pair and no
explicit quantifier over future contour depths in each witness:
\[
 \mathrm{MLC}\ \Longleftrightarrow\
 \forall k\ge1\ \exists j\ge1\ \forall\text{ valid finite witnesses}:
       S_N(c,d,u;2^{-j})<2^{-k}.
\]
Strict inequalities are sound here: in the converse the supremum
may equal the threshold, which still bounds \(\Delta\) for every k.

There is also an alternative to global connected-component selection
for an individual exterior root in a lower witness. The open
region \(|P_N|>4\) is connected (Section 2), hence polygonally
connected. Connect a positive real rational anchor \(a\) with
\(P_N(a)>4\) to a Gaussian-rational parameter \(c\) by a polygonal
path in this region with Gaussian-rational vertices. Such paths
exist: compact polygonal paths have positive clearance from the
closed complement, so rational approximation preserves inclusion.
Subdivide until each segment \(z(t)\), starting at \(z_0\), satisfies
\[
 |P_N(z(t))-P_N(z_0)|^2<|P_N(z_0)|^2/4
 \quad(0\le t\le1).
\]
Uniform continuity and a positive minimum of \(|P_N|\) on the
compact path ensure such a finite subdivision (rational endpoints
suffice). Segment inclusion in \(|P_N|>4\) and the displayed
inequality are univariate real polynomial inequalities with
rational coefficients, so are decidable exactly. At the end of
a segment multiply the tracked root by the unique \(d_N\)-th
root of \(P_N(z_1)/P_N(z_0)\) with maximal real part among all
its roots. This is the principal root: the ratio stays in the
disk of radius \(1/2\) around 1 and therefore admits a continuous
argument in \((-\pi/2,\pi/2)\); dividing this argument by \(d_N\)
selects uniquely the root nearest the positive real direction.
The uniqueness follows by comparing the absolute angles of all
roots modulo \(2\pi\); for \(d_N=1\) it is immediate. The
maximal-real-part condition is itself real algebraic and decidable.
Starting at the positive root at \(a\), continuation gives precisely
the normalized \(Q_N(c)\). No radial crossing or global phase alias
is allowed. All of these claims use the same normalized-root
construction already justified in Section 2.

This makes the dual lower certificates enumerable by rational
paths, polynomial checks, algebraic root isolation, and rational
lower bounds on \(S_N\), without a CAD of the complete shell.
For each fixed rational \(\delta>0\), \({\cal L}(\delta)\) is
lower semicomputable. Neither upper semicomputability nor a
decision algorithm for MLC follows. The path-lifting and
dual infimum/supremum characterization in this subsection are
written consequences, not additional Lean kernel claims.


## III. Escape-derivative rigidity and sparse dangerous angular cells

The goal here is a direct dynamical restriction on the collision mechanism,
not another arbitrary approximation criterion. Let \(d_n=2^n\),
\(p_n(u)=Q_n^{-1}(4^{1/d_n}u)\), and let
\[
 J_0=1,\qquad J_{n+1}=2P_nJ_n+1,\qquad
 a_n(u)=|J_n(p_n(u))|^{-1}.
\]
The derivative is with respect to the parameter, not the dynamical
phase-space multiplier. By induction \(J_n=P_n'\). The proof in Section 2
that the normalized root is univalent on \(|P_n|>2\) makes \(J_n\ne0\)
there, including every contour point.

### A. Physical one-generation motion is comparable to the inverse tangent

For every \(u\in S^1\) and every \(n\ge0\),
\[
 \boxed{\frac25a_{n+1}(u)\le |p_{n+1}(u)-p_n(u)|
                     \le80a_{n+1}(u).} \tag{III.1}
\]
This is a two-sided comparison on the actual parameter contours.

Indeed, set \(c=p_n(u)\), \(D=d_{n+1}\), \(c'=p_{n+1}(u)\).
Then \(P_{n+1}(c')=4u^D\) and
\(P_{n+1}(c)=16u^D+c\), with \(|c|\le4\).
On the raw half-plane \(\Re W>2\) choose the holomorphic branch
\[
 h(W)=Q_{n+1}^{-1}\big(u\exp(D^{-1}\operatorname{Log}W)\big).
\]
This is injective, because the principal root is injective on the
half-plane and the normalized inverse is injective. It satisfies
\(P_{n+1}(h(W))=u^D W\), hence \(h(4)=c'\) and
\(|h'(4)|=1/|J_{n+1}(c')|\).
The normalized-root correction identity in Section 2 ensures
\(h(16+c/u^D)=c\): this is a specified lifted sheet, not a freely chosen
root of \(P_{n+1}(x)=P_{n+1}(c)\).
Explicitly \(Q_{n+1}(c)=Q_n(c)\exp(D^{-1}\Log(1+c/P_n(c)^2))\),
and \(\Log(16+c/u^D)=\log16+\Log(1+c/(16u^D))\).

Use \(W=4/(1-z)\), the conformal bijection from the disk onto
\(\Re W>2\) taking zero to 4. For \(v=c/u^D\) the outer point
corresponds to \(z=(12+v)/(16+v)\). Since \(|v|\le4\),
\[
 2/5\le |z|\le4/5.
\]
The lower inequality follows from \(|12+v|\ge8,\ |16+v|\le20\).
For the upper inequality, expand squares:
\[
25|12+v|^2-16|16+v|^2=-496+88\Re v+9|v|^2\le0.
\]
The normalized disk schlicht growth theorem, applied to \(h(4/(1-z))\)
whose derivative at zero has magnitude \(4a_{n+1}(u)\), gives
\[
 4a_{n+1}(u)\frac{|z|}{(1+|z|)^2}
 \le|c-c'|\le
 4a_{n+1}(u)\frac{|z|}{(1-|z|)^2}.
\]
The claimed constants follow (not claimed optimal).

### B. A finite global energy budget from disjoint physical escape bands

Let \(\mathcal A_n=\{3<|P_n|<5\}\). At \(|P_n|\ge3\),
\(|c|\le|P_n|\): if \(|c|\ge3\), start at \(P_0=c\) and use
\(|P_{j+1}|\ge |P_j|^2-|c|\ge2|P_j|\); otherwise immediate.
Thus once a parameter enters \(\mathcal A_n\), every later iterate
has modulus greater than six. The bands are pairwise disjoint.
If \(n\ge1\), every point in \(\mathcal A_n\) has \(|c|<3\):
otherwise \(|P_1|\ge6\) and subsequent moduli grow. These facts
are exact quadratic orbit statements.

Write \(V_n=\operatorname{Area}(\mathcal A_n)/\pi\); consequently
\(\sum_{n\ge1}V_n\le9\). The bands are outside M; subtracting its area
would improve the bound but is not needed.

For fixed \(n\ge1\) and fixed raw unit phase \(\xi\), the \(d_n\)
preimages of \(4\xi\) are exactly \(p_n(u)\) with \(u^{d_n}=\xi\).
The open disk \(B(4\xi,1)\) lies in \(3<|W|<5\).
It has \(d_n\) distinct inverse branches of \(P_n\), with pairwise
disjoint image domains in \(\mathcal A_n\); this follows directly
by lifting the \(d_n\) roots on this simply connected disk to the
univalent \(Q_n\) inverse, retaining the sheet labels.
For each branch \(H\) centered at \(p_n(u)\), the area formula and
the mean-square inequality for holomorphic \(H'\) give
\[
 \operatorname{Area}(H(B(4\xi,1)))=
 \int_{B(4\xi,1)}|H'|^2\,dA\ge\pi|H'(4\xi)|^2=\pi a_n(u)^2.
\]
The inequality also follows by expanding \(H'\) in its disk power
series and integrating on concentric smaller disks, then taking the
increasing limit. Summing disjoint images proves the **finite raw
fiber budget**, uniformly in \(\xi\):
\[
 \boxed{\sum_{u^{d_n}=\xi}a_n(u)^2\le V_n,\qquad
        \sum_{n\ge1}V_n\le9.} \tag{III.2}
\]
The weaker disk-only version follows from the classical Koebe
quarter theorem: the branch image contains the physical disk of
radius \(a_n(u)/4\). Its finite packing inequality (across arbitrary
positive depths and same-depth disjoint branches) is proved in Lean,
with total squared reciprocal-tangent budget 144 instead of 9.
The area-formula strengthening above is written.

In particular \(\alpha_n=\max_{u\in S^1}a_n(u)\) satisfies
\[
 \sum_{n\ge1}\alpha_n^2\le9,\quad \alpha_n\to0,\quad
 \sum_{n\ge1}\max_u|p_n(u)-p_{n-1}(u)|^2\le57600.
\]
Hence successive contours converge uniformly *to one another*,
and the minimum actual \(|P_n'|\) on \(|P_n|=4\) tends to infinity.
This is not uniform convergence of the contours themselves.

Integrate III.2 over the raw angle with normalized Haar measure.
The covering \(u\mapsto u^{d_n}\) averages the \(d_n\) inverse
phases, so \(\int a_n(u)^2\,d\sigma(u)\le 2^{-n}V_n\).
By III.1, Cauchy--Schwarz (first for finite sums, then monotone
convergence), and the triangle inequality in \(L^2\),
\[
 \boxed{\left\|\sum_{n\ge N}|p_n-p_{n-1}|\right\|_{L^2(\sigma)}
  \le80\sqrt{2^{1-N}\sum_{n\ge N}V_n}.} \tag{III.3}
\]
The same bound holds for the \(L^2\) norm of the difference between
\(p_{N-1}\) and the almost-everywhere limit of the contours. In
particular the contour sequence converges in \(L^2\) at least
exponentially in the depth, with absolute pointwise convergence
almost everywhere, whether or not MLC is true. This shows why
mean-square error alone cannot resolve the collision conjecture.

At a *fixed* escaped parameter, the true derivative recurrence
also gives \(|J_{n+1}|\ge 2|P_n||J_n|-1\ge5|J_n|\)
when \(|P_n|\ge3,\ |J_n|\ge1\). It does **not** compare the
moving parameters \(p_n(u)\) and \(p_{n+1}(u)\). A purported
contraction proof confusing these parameters would be invalid.

### C. Polynomial sparsification of the exponentially large phase grid

At depth \(n\ge1\), partition the angular circle into \(32d_n\)
equal half-open cells, centered at
\[
 u_{n,j}=\exp(2\pi i j/(32d_n)),\quad 0\le j<32d_n.
\]
Use circular distance to assign each point to its nearest center;
ties are assigned consistently. For \(u\) in its cell,
\[
 |4u^{d_n}-4u_{n,j}^{d_n}|\le\pi/8<1/2.
\]
On the raw inverse disk of radius one about \(4u_{n,j}^{d_n}\),
the lift at \(u\) is the same branch as at the center: the short
raw circular arc stays in the disk and the continuous normalized
phase lift fixes the sheet. By Koebe derivative distortion at
normalized radius at most \(1/2\),
\[
 a_n(u)\le\frac{1+1/2}{(1-1/2)^3}a_n(u_{n,j})=12a_n(u_{n,j}).
\]
The grid separates into 32 residue classes modulo 32, each
class a single raw fiber, so
\[
 \sum_{j=0}^{32d_n-1}a_n(u_{n,j})^2\le32V_n .
\]

Take \(\tau_n=1/(n+1)^2\). Call a cell active if its center
has \(a_n>\tau_n/12\). Let \(H_n\) denote the union of the active
cells, \(M_n\) their number. Then
\[
 \boxed{M_n\le4608(n+1)^4 V_n,\qquad
       \sum_{n\ge1}\frac{M_n}{(n+1)^4}\le41472.} \tag{III.4}
\]
Thus only polynomially many angular cells can be dangerous at
each depth, although the grid itself has exponentially many cells.
All centers and derivative comparisons are algebraic: the phase
centers are roots of unity, \(P_n(p_n(u_{n,j}))=4u_{n,j}^{d_n}\),
and normalized sheet selection is as in Sections 3 and II.G.
No floating-point root ordering is allowed. We claim sparsity of
the output, not polynomial running time in n.

On every inactive cell, III.1 gives
\(|p_n(u)-p_{n-1}(u)|\le80\tau_n\).
If \(\widehat D_n(u)=\mathbf 1_{H_n}(u)(p_n(u)-p_{n-1}(u))\),
then for any \(M\ge N\ge1\)
\[
 \boxed{\sup_u\left|p_M(u)-p_{N-1}(u)
           -\sum_{n=N}^M\widehat D_n(u)\right|\le 80/N.} \tag{III.5}
\]
This preserves the *signed complex displacement*; do not replace
the active sum by its absolute values in an equivalence claim.
By the phase and height estimates of Section 2 and the ordinary
uniform-limit criterion (or the single-contour invariant II.5),
MLC holds iff \(p_n\) converges uniformly. Therefore
\[
 \boxed{\mathrm{MLC}\ \Longleftrightarrow\
 \lim_{N\to\infty}\sup_{M\ge N,u\in S^1}
      \left|\sum_{n=N}^M\widehat D_n(u)\right|=0.} \tag{III.6}
\]
This is an exact pruning theorem: all but the polynomially sparse
active cells can be discarded with a certified uniform error.
The remaining mechanism is coherent signed drift across
overlapping cells, not the behavior of all \(2^n\) phases.

### D. A concrete obstruction to non-MLC, and what it does not prove

Let \(T_N=\sum_{n\ge N}\alpha_n^2\), which tends to zero by III.2.
For a block of depths \(N,\ldots,M\) and phase \(u\), let \(K\)
count the active levels containing \(u\) in that block.
III.5 and finite Cauchy--Schwarz give
\[
 |p_M(u)-p_{N-1}(u)|\le80/N+80\sqrt{K T_N}. \tag{III.7}
\]
In particular an eventual uniform bound on the number of
overlapping active levels per phase would prove MLC, without any
renormalization or width hypothesis. More generally \(K T_N\to0\)
uniformly over future finite blocks suffices.

If MLC is false, failure of the uniform Cauchy criterion supplies
some \(\epsilon>0\) and arbitrarily late blocks and phases with
displacement at least \(\epsilon\). For every sufficiently large
cutoff \(N\) a block starting no earlier than \(N\) has
\[
 \boxed{K\ge \epsilon^2/(25600 T_N)}
\]
(by taking \(80/N\le\epsilon/2\)). Thus arbitrarily many distinct
levels of sparse active cells must have a common angular point,
and their **signed** displacements must fail to cancel. There is
no claim that a single infinite nested active chain follows from
arbitrarily long finite overlaps. A binary tree with marks only on
branches which first take a right turn after \(m\) left turns and
then take \(m\) further steps has arbitrarily long finite marked
branches but no infinite branch with infinitely many marks.
Moreover sparsity and square summability alone do not prove
bounded overlap: nested cells can carry nonsummable amplitudes
\(1/n\) with finite squared mass. These are explicit failures of
the tempting shortcuts, not counterexamples to MLC.

The set \(E=\limsup H_n\) has Hausdorff dimension zero: each
active cell has arc length \(2\pi/(32\,2^n)\), and for every
\(s>0\), the sum of the \(s\)-powers of diameters of active cells
in the tail tends to zero by III.4. Outside E the contour samples
converge absolutely (only finitely many active steps). They also
give the ordinary nontangential exterior limit: any exterior
sequence tending in a fixed Stolz cone to phase u has a first
radius-four crossing n tending to infinity, with height comparable
to \(2^{-n}\) by Section 2. Its normalized phase differs from u
by \(O(2^{-n})\). In the normalized raw coordinate, radial motion
from \(|P_n|\in[4,20]\) to 4 at fixed phase is in the same
holomorphic inverse sheet; its physical distance is at most
\(16\alpha_n\). To justify the bound, \(1/P_n'\) is holomorphic
on \(|P_n|>2\) and, for \(n\ge1\), tends to zero at infinity.
The maximum modulus principle on \(|P_n|\ge4\) bounds its norm
by \(\alpha_n\). A raw radial path of length at most 16 proves
the estimate. On the contour the derivative with respect to the
angular coordinate has magnitude \(4d_n a_n\), so changing phase
by arc length \(O(2^{-n})\) moves the point by \(O(\alpha_n)\).
This tends to zero. Hence a non-singleton full impression at an
angle outside E, if one exists, necessarily involves tangential
approach. Classical radial and nontangential convergence results
are not novel here; III.4--III.7 are the explicit orbit-polynomial
sparsification and quantitative overlap restriction.

### E. Verification boundary

The actual tangent recurrence, fixed-parameter expansion,
cross-generation disjointness, radius-three containment,
raw Möbius ratio, finite Koebe constants, physical disk packing,
inverse tangent disk budget, cell-count inequality, finite overlap
bound and masked-error inequality are Lean declarations in the
existing module. The normalized conformal root construction,
Koebe growth/distortion/quarter theorem, area change of variables,
full angular sampling realization and asymptotic consequences
are written analytic arguments. In particular the Koebe-based
disk inclusion is an explicit premise of inverse_tangent_disk_budget,
not claimed as a Lean theorem about all contours. Classical sources:
P. L. Duren, *Univalent Functions* (Springer, 1983), Chapter 2,
growth, distortion and covering theorems; standard holomorphic
area formula and mean-square inequality. Compare Beurling's
classical exceptional-set results for radial limits and variation.
No historical-priority claim. The actual unresolved new gate is
control of the signed active-cell overlap of the true quadratic
parameter tangents; this packet does not assert that gate or MLC.


### F. Stronger compression: a sparse signed dyadic tree with finite weights

The angular derivative identity on the true contour is
\[
 |(d/d\theta)p_n(e^{i\theta})|=4d_n a_n(e^{i\theta}).
\]
For a genuinely nested grid, take \(L_n\) to be the smallest power
of two at least \(32(n+1)^2\), with \(n\ge1\). Thus
\(32(n+1)^2\le L_n<64(n+1)^2\).
Partition the circle into \(L_nd_n\) dyadic half-open intervals
with midpoint phases \(v_{n,j}=\exp(2\pi i(j+1/2)/(L_nd_n))\).
Unlike the centered grid in Section C, these partitions are nested.
Set \(D_n=p_n-p_{n-1}\), \(\tau_n=(n+1)^{-2}\).
Since \(\alpha_n\le3\) for positive depths and \(\alpha_0=1\),
the derivative identity bounds the variation of \(D_n\)
over any such cell from its midpoint by
\[
 \frac{4\pi\alpha_n+2\pi\alpha_{n-1}}{L_n}
 \le\frac{18\pi}{L_n}<2\tau_n .
\]
Keep a cell only when \(a_n(v_{n,j})>\tau_n\). Give it the
**constant signed complex algebraic weight** \(w_{n,j}=D_n(v_{n,j})\);
all other weights are zero. If \(W_n(u)\) denotes the weight of the
cell containing \(u\), III.1 gives \(\|D_n-W_n\|_\infty\le82\tau_n\).
The residue classes modulo \(L_n\) are raw fibers, including
the fixed midpoint phase offset, so their squared tangent
mass is at most \(L_n V_n\) by III.2.
Writing \(K_n\) for the number of retained cells,
\[
 \boxed{K_n\le64(n+1)^6 V_n,\qquad
        \sum_{n\ge1}K_n/(n+1)^6\le576.} \tag{III.8}
\]
Consequently for every finite block
\[
 \boxed{\sup_u|p_M(u)-p_{N-1}(u)-\sum_{n=N}^M W_n(u)|\le82/N.}
 \tag{III.9}
\]

Now identify each retained dyadic interval by its binary word.
Among a finite set of retained cells, all cells containing one
phase are nested; their weights sum along the ancestors of the
deepest retained cell that the phase belongs to. With a variable
stopping depth \(m\in[N,M]\), every retained cell is itself a
realizable final prefix, even if its descendants partition it at
later depths. Thus the maximum over phases and stopping depths
of the norm of the retained signed sum is **exactly** the maximum
of zero and the norms of the ancestor sums over just the retained
nodes of the finite block. This is the finite prefix-collapse
theorem, not an approximate scan over angular coordinates.
The same statement for one fixed terminal depth needs to retain
the coverage of descendants; the variable-stop maximum avoids
that issue.

In particular once the sparse weights are extracted, all finite
block maxima can be computed by sorting their binary addresses
and maintaining ancestor sums, with no traversal of exponentially
many empty leaves and no continuous optimization. The weights
are algebraic numbers obtained from actual normalized polynomial
roots. Their exact extraction need not be polynomial-time in depth.
MLC is equivalent to the vanishing of the maximum signed tail
prefix sums of this single sparse weighted dyadic tree. The tree
is not a postulated combinatorial model: its vertices and weights
are generated by the actual quadratic recurrence and III.9 is a
uniform error bound. Lean formalizes the finite prefix collapse
in deepest_active_prefix and signed_path_collapse.

### G. Direct quadratic tangent target and a sharp asymptotic ceiling

The uniform displacement constant in III.1 can be improved from
80 to 16 when using the global maximum \(\alpha_{n+1}\) rather
than the phase-dependent reciprocal tangent. Along the straight
raw path \(4+t(12+v)\), the real part is at least four.
The norm of \(1/J_{n+1}\) on \(|P_{n+1}|\ge4\) is at most
\(\alpha_{n+1}\) by maximum modulus and decay at infinity.
The correctly lifted path has raw length at most 16. Therefore
\[
 \boxed{\|p_n-p_{n-1}\|_\infty\le16\alpha_n,\quad
        \sum_{n\ge1}\|p_n-p_{n-1}\|_\infty^2\le2304.}
 \tag{III.10}
\]
Let \(m_n=\min_{|P_n|=4}|P_n'|=1/\alpha_n\).
Any eventual uniform lower bound \(m_n\ge C n^{1+\eta}\)
with \(\eta>0\) would prove MLC by summing III.10. In particular
the candidate \(m_n\ge Cn^2\) would give MLC and the
inverse-logarithmic angular modulus:
\[
 |f(e^{i\theta})-f(e^{i\phi})|
 \le32\sum_{n>N}\alpha_n+4d_N\alpha_N|\theta-\phi|
 =O\big(1/\log(1/|\theta-\phi|)\big)
\]
by choosing \(N\) comparable to \(\log_2(1/|\theta-\phi|)\).

The exponent 2 is not an arbitrary wish. It is the **largest
possible uniform polynomial exponent**, using the published
landing witness of Bielefeld--Fisher--von Haeseler (1988 MPIM
preprint, Claim 4.0, printed pp. 14--15; 1993 publication),
also cited in the archive's boundary-spectrum note:
\[
 \theta_j=2\pi(1/3+1/(4^j-1)),\quad
 c_j=-1+\tfrac14e^{2\pi i/j},\quad c_\infty=-3/4.
\]
The rays at those angles land at \(c_j\), with angle \(2\pi/3\)
landing at \(c_\infty\). In fact
\[
 \boxed{\liminf_{N\to\infty}N\sum_{n>N}\alpha_n
              \ \ge\ \pi/32.} \tag{III.11}
\]
If \(\sum\alpha_n\) diverges this is automatic (extended-real
tail). Otherwise III.10 proves MLC, so the continuous boundary
map has the cited landing values. Use
\(j=\lceil N/2+2\log_2(N+1)\rceil\).
The angular separation is \(O(2^{-N}(N+1)^{-4})\),
and \(\alpha_N\le3\); the finite contour angular error
\(4d_N\alpha_N|\theta_j-\theta_\infty|\) is \(O(N^{-4})\).
Meanwhile
\(N|c_j-c_\infty|=(N/2)\sin(\pi/j)\to\pi\).
The last displayed modulus inequality yields III.11.
Consequently
\[
 \boxed{\liminf_{n\to\infty}\frac{m_n}{n^2}
             \le32/\pi.} \tag{III.12}
\]
Indeed if the liminf were larger, choose a constant
\(C>32/\pi\) below it, sum \(1/(Cn^2)\) and contradict III.11.
This does not prove a positive lower bound of quadratic order.
It rules out every uniform superquadratic growth law, and
identifies the quadratic target as a sharp possible exponent.

### H. Exact finite verification of the quadratic target

The standard-library script check_tangent_min.py proves by
complete branch-and-bound that
\[
 |P_n(c)|=4\ \Longrightarrow\
 |J_n(c)|>(n+1)^2,\qquad n=3,\ldots,10.
 \tag{III.13}
\]
There is no angular sampling in this test. All potential contour
parameters lie in \(|c|<3\); conjugation symmetry permits restriction
to the upper half-plane. Closed dyadic squares partition the
covering rectangle. The verifier propagates integer centers on
scale \(S=2^{48}\) and Euclidean error radii \(E,F\) for \(P,J\).
For a square of coordinate half-width \(h/S\), the parameter
radius \(r=2h/S\) is conservative. In unscaled variables the
sound updates before rounding are
\[
 E'\le 2|p|E+E^2+r,\qquad
 F'\le2(|p|F+|j|E+EF).
\]
Here \(p,j\) denote centers, not exact orbit values. Each new
center coordinate is rounded down by integer division, so its
Euclidean rounding error is less than \(2/S\). Integer ceiling
division and integer square root upper/lower norm bounds give
the two certified next radii. Lean declarations orbit_disk_error
and tangent_disk_error prove the two unrounded inequalities.
The integer rounding and complete quadtree logic are checked by
the explicit exact script, not claimed kernel-certified.

A box can be excluded only by its distance from the radius-three
parameter disk, a certified earlier radius-four crossing (which
forces later modulus greater than four), a terminal modulus
strictly below/above four, or a terminal derivative lower bound
strictly above the threshold. Oversized intermediate enclosures
are subdivided, never accepted as exclusions; the depth or
box-count cap causes an explicit failure. Thus PASS proves the
finite universal inequality, not merely agreement with a plotted
contour. The independently executed exact runs covered depths
3--10; depth 10 visited 803638 boxes. Depths 1 and 2 are deliberately
not included: the threshold with constant one is false already
in these small degrees. No extrapolation of III.13 is made.

The optional floating-point script probe_tangent.py independently
tracks the normalized sheets along the actual half-plane raw
transport of III.1. A dense full-circle grid through n=12 and
targeted samples near rational angles through n=128 gave the
smallest sampled derivatives near the basilica angles 1/3,2/3,
with sampled \(|J_n|/(n+1)^2\) near 1.26--1.30 at larger tested
depths. A 256-bit Thue--Morse angle truncation was also sampled.
These are *not* rigorous global minima or an asymptotic result;
the exact global checks are only III.13. The quadratic bound
remains an open target. The numerical data merely identify
where a stronger attempted proof should be stress-tested.

An algebraic positive-real mechanism illustrates why quadratic
growth is plausible but cannot simply be transferred to all
parameters. For \(c>1/4\) with \(P_n(c)=4\), put \(x_j=P_j(c)\),
\(\delta_j=x_{j+1}-x_j=(x_j-1/2)^2+c-1/4>0\), and
\(S_j=x_jJ_j(c)/\delta_j\). Since
\(\delta_{j+1}=(x_j+x_{j+1})\delta_j\),
\[
 S_{j+1}=\frac{2x_{j+1}}{x_j+x_{j+1}}S_j+
          \frac{x_{j+1}}{\delta_{j+1}}
 \ge S_j+\frac{x_{j+1}}{\delta_{j+1}} .
\]
Hence \(S_n\ge\sum_{j=0}^{n-1}x_j/\delta_j\).
Positive increments sum to \(4-c\le4\), so Cauchy--Schwarz
gives \(\sum_{j<n}1/\delta_j\ge n^2/4\).
As \(x_j\ge1/4,\ \delta_n\ge12,\ x_n=4\),
\[
 \boxed{J_n(c)\ge3n^2/16.} \tag{III.14}
\]
The scalar ratio and reciprocal mass inequalities are formalized
in Lean. The substitution above is written. For complex parameters,
the same increment identity holds but the summands are complex
and may cancel; positivity cannot be asserted. This is a genuine
source of difficulty in trying to extend the real argument.
The next substantive target is to exclude sufficiently severe
complex cancellations, or prove a weaker uniform exponent >1
or an equivalent signed sparse-tree tail estimate.

Reference for the sharp ceiling III.11--III.12: the original
1988 source, Claim 4.0 and remark, pp. 14--15,
https://archive.mpim-bonn.mpg.de/3259/1/preprint_1988_46.pdf#page=15 .
The landing witness is classical and imported; the derivative
tail deduction is the new combination. No historical-priority
claim or MLC status change.


### I. A sharp obstruction to a naive inward derivative induction

The exterior inverse region \(|P_n|>2\) cannot be replaced by
\(|P_n|>r\) for any fixed \(r<2\) uniformly in n. This is not
just a limitation of the existing proof:
\[
 \boxed{\forall n\ge3\ \exists b_n\in(-2,-1):
    J_n(b_n)=0,\qquad
    |P_n(b_n)|\ge2-(2/3)^{n-2}.} \tag{III.15}
\]
To see this, let \(a_k\) be the smallest real zero of \(P_k\) in
\([-2,-1]\), for \(k\ge1\). Such zeros exist by induction:
\(a_1=-1\), \(P_{k+1}(-2)=2\) and \(P_{k+1}(a_k)=a_k<0\).
Therefore \(a_{k+1}<a_k\). Continuity and the leftmost choice
give \(P_j(a_k)>0\) for \(1\le j<k\).

Write \(s=a_k+2\in(0,1]\) and \(e_j=2-P_j(a_k)\), for
\(1\le j\le k\). Then \(e_1=3s-s^2\ge2s\) and
\(e_{j+1}=4e_j-e_j^2-s\). Since \(0\le P_j(a_k)\), \(e_j\le2\).
If \(2s\le e_j\le2\), the recurrence gives
\(e_{j+1}\ge(3/2)e_j\). Thus \(e_k=2\ge2s(3/2)^{k-1}\),
or \(a_k+2\le(2/3)^{k-1}\).

For \(n\ge3\), \(P_n(a_{n-1})=a_{n-1}<-1\).
But \(P_n(-2)=2\) and \(P_n(-1)\ge-1\).
The minimum of the real polynomial \(P_n\) on \([-2,-1]\)
is consequently attained at an interior point \(b_n\).
Fermat's rule gives \(J_n(b_n)=0\), while
\(P_n(b_n)\le a_{n-1}\le -2+(2/3)^{n-2}\).
This proves III.15. These are genuine real parameters in M,
not hypothetical critical values outside the physical set.
Combined with the exterior univalence for \(|P_n|>2\),
this proves the uniform threshold two is sharp.

This obstruction is relevant to the proposed tangent-growth
attack: if \(|P_{n+1}(c)|=4\), the predecessor \(P_n(c)\)
need not remain above radius two. One cannot transfer an
exterior derivative lower bound at depth n to the entire
needed predecessor region without addressing these interior
critical values. The actual negative real zeros, defect-growth
bound, derivative identity, interior minimum and critical-value
conclusion are included in Lean as nested_negative_real_zeros,
near_two_root_bound, and actual_critical_values_approach_two.
The all-depth critical-value obstruction is independent of MLC.


## IV. Escape-clearance duality: a metric attack on the tangent target

The strongest open target in III is a lower bound for the *minimum*
actual parameter tangent \(m_n=\min_{|P_n|=4}|J_n|\). The new step
changes the object one has to estimate: the radius of an actual
Mandelbrot-free parameter disk. The following bound uses the genuine
critical-orbit polynomials and works without local connectivity,
without any uniform boundary extension, and without a global
Böttcher map in its analytic proof.

### A. An actual disk Harnack theorem from finite logarithms

Let \(G(c)=\texttt{parameterEscape}(c)\), and suppose \(B(c,r)\)
lies entirely in \(\{G>0\}\), with \(r>0\).
For every \(n\), \(P_n\) has no zero on this disk: a zero returns
the critical orbit to zero and hence belongs to \(M=\{G=0\}\).
Thus \(J_n/P_n\) has a primitive \(g_n\) on the disk.
Normalize it at the center by a complex logarithm of \(P_n(c)\).
Differentiating \(e^{-g_n}P_n\) shows that it is identically one,
and therefore
\[
 g_n'=J_n/P_n,\qquad \Re g_n=\log|P_n|.
\]
The logarithms here are genuine local analytic lifts, not pointwise
principal logarithms across a cut.

Here is the elementary Schwarz estimate used twice. If a
holomorphic \(f\) on \(B(c,r)\) has positive real part, set
\(a=f(c)\) and \(T=(f-a)/(f+\bar a)\).
Then \(|T|\le1,\ T(c)=0\). Schwarz gives \(|T(z)|\le1/2\)
for \(|z-c|<r/2\). The identity
\(f+\bar a=(f-a)+2\Re a\) yields
\[
 |f(z)-f(c)|\le2\Re f(c),\quad
 \Re f(z)\le3\Re f(c),\quad
 r|f'(c)|\le4\Re f(c).                         \tag{IV.1}
\]
The derivative inequality is Schwarz again, now on the half disk.

On the compact closed disk of radius \(r/2\), \(G\) has a positive
minimum by the already formalized continuity of parameterEscape.
Uniform scalar escape-rate convergence implies that for every
sufficiently large \(m\), \(|P_m|>1\) throughout that closed disk.
Apply IV.1 to \(g_m\) on \(B(c,r/2)\); multiply by \(2^{-m}\)
and take the limit. This gives an actual, uniform disk Harnack
inequality directly from finite polynomials:
\[
 G(z)\le3G(c)\quad (|z-c|<r/4).                \tag{IV.2}
\]
The construction does not assume analytic uniformization of the
parameter plane; in Lean the limit is taken using the existing
scalar escape convergence. This also avoids a hidden assumption
that a particular global branch of the logarithm exists.

### B. A uniform finite derivative bound from physical clearance

Suppose \(|c|\le4,\ 4\le|P_n(c)|\le20,\ 0<r\le4\),
and \(B(c,r)\cap M=\varnothing\).
On \(B(c,r/4)\), \(|z|\le6\). The formal scalar error estimate
for the actual orbit gives
\[
 G(c)\le2^{-n}(\log20+\log5),\quad
 \log|P_n(z)|\le2^nG(z)+\log7.
\]
Using IV.2 and \(C=3(\log20+\log5)+\log7+1\), the analytic
function \(C-g_n\) has positive real part on \(B(c,r/4)\).
Its derivative at \(c\) has norm \(|J_n(c)|/|P_n(c)|\).
IV.1 gives the uniform bound
\[
 \boxed{r|J_n(c)|\le320C.}                     \tag{IV.3}
\]
In fact the proof before discarding \(\log|P_n(c)|\) gives
\(r|J_n(c)|\le16|P_n(c)|(C-\log|P_n(c)|)\).
The coarse universal constant in IV.3 avoids any numerical
evaluation of logs. This is a derivative **upper** bound; in
the duality it is used to bound the clearance above by the
reciprocal tangent, not to assert a derivative lower bound.

Taking \(r=\operatorname{dist}(c,M)\) is legitimate:
\(0\in M,\ |c|\le4\), the disk is open and misses \(M\), and
positive distance holds because the escaping parameter is
outside the closed zero locus. We obtain
\[
 \operatorname{dist}(c,M)\le K/|J_n(c)|,\quad K=320C.
\]
Conversely the normalized inverse branch over the raw disk
\(B(P_n(c),1)\) exists by the earlier exterior univalence;
for \(|P_n(c)|\ge4\) the entire disk lies in \(|W|>3\).
Koebe quarter puts a parameter disk of radius \(1/(4|J_n(c)|)\)
inside its inverse image, which avoids \(M\).
Thus, on the actual first-escape shell under \(|c|\le4\),
\[
 \boxed{\frac1{4|J_n(c)|}\le\operatorname{dist}(c,M)
          \le\frac{K}{|J_n(c)|}.}              \tag{IV.4}
\]
The lower half is the classical Koebe distance estimate applied
to a *finite polynomial inverse branch*, not to the boundary
of M. The upper half is proved directly from the true scalar
escape-rate approximation and the disk Harnack theorem.

### C. Exact equivalence of quantitative escape-gap and tangent targets

Let \(K_n=\{|P_n|\le4\}\), and
\[
 h_n=\max_{c\in K_n}\operatorname{dist}(c,M),\qquad
 \alpha_n=\max_{|P_n|=4}|J_n|^{-1}.
\]
These are well defined: \(K_n\) is compact, contains M, and is
contained in \(|c|\le4\). The sets are decreasing by the
strict radius-four escape propagation and their intersection
is exactly M. Thus \(h_n\) is the actual Hausdorff distance,
monotone and tending to zero. For \(c\in K_n\setminus M\),
let \(m\) be the first *strict* crossing \(|P_m(c)|>4\).
If \(m>n\), the preceding modulus is at most four, so
\(|P_m(c)|\le20\). On \(|P_m|\ge4\), maximum modulus applied
to \(1/J_m\) (holomorphic on \(|P_m|>2\) and tending to zero
at infinity for \(m\ge1\)) gives \(|J_m(c)|^{-1}\le\alpha_m\).
IV.4 gives \(h_n\le K\sup_{m>n}\alpha_m\).
Conversely every later contour \(|P_m|=4\), \(m>n\), lies
in \(K_n\) by escape propagation, so IV.4 gives
\[
 \boxed{\frac14\sup_{m>n}\alpha_m\le h_n
        \le K\sup_{m>n}\alpha_m.}             \tag{IV.5}
\]
This comparison is uniform in n. In particular for any
\(p>0\), the following are exactly equivalent as big-O bounds
(with possibly different constants):
\[
 h_n=O(n^{-p})
 \quad\Longleftrightarrow\quad
 \alpha_n=O(n^{-p})
 \quad\Longleftrightarrow\quad
 m_n=\Omega(n^p).
\]
Consequently a single geometric quantitative assertion
\[
 \forall c\notin M,\ |c|\le4:\quad
 \tau(c)\le A\operatorname{dist}(c,M)^{-1/p}+A
 \quad\text{for some }p>1
\]
(where \(\tau\) is first strict radius-four escape)
would prove MLC by the existing III.10 uniform displacement
bound. The implication follows by translating \(\tau>n\)
to \(c\in K_n\) and summing \(\alpha_n\).
Conversely a bound \(h_n=O(n^{-p})\) implies such a clock
bound (adjust the additive constant at finite small n).
This is **not** a claim that a power-law Hausdorff rate holds.
It removes complex susceptibility cancellation from the
statement of the new sufficient target: one may instead
seek a uniform escape-time bound for disks known to avoid M.

The sharp possible exponent ceiling III.12 now applies also
to this Hausdorff approximation rate: no exponent strictly
larger than two can hold. If the quadratic target is true,
the physical finite polynomial neighborhoods approach M
at quadratic inverse depth, while III.10 yields the
inverse-log angular modulus. These are distinct metrics,
and neither is promoted to a known theorem.

### D. Scope and formalization

PhaseLockedEscapeClearance.lean develops the local analytic
logarithm construction, positive-real-part Schwarz bounds,
actual parameter escape Harnack, and IV.3 on the genuine
polynomial recurrence. The source is checked in the weighted
Lean workflow. The global normalized-root inverse/Koebe
direction in IV.4, maximum-modulus on the exterior, and
compactness/endgame in IV.5 remain written; no claim is
made that the full Hausdorff equivalence is already formalized
in Lean. The classical distance-estimator relationship between
the parameter Green function derivative and distance to M
is well known (e.g. Hertling, *Is the Mandelbrot set computable?*,
discussion following Proposition 15); the new packet gives
a finite-orbit Harnack proof and a comparison with the
Hausdorff error of the specific nested polynomial sublevels.
No priority assertion. The missing quantitative escape-gap
estimate is open, and no MLC status changes.


### E. Effective convergence, and its exact computability content

We can discard transcendental constants in the upper bound:
\(\log t\le t-1\) gives \(320C\le24320<25000\).
Using \(K=25000\) in IV.4--IV.5 makes the modulus transfer
entirely rational. The new Lean declarations construct the
actual closed compact zero locus \(M_0=\{G=0\}\), the decreasing
compact polynomial sublevels \(K_n\), their exact intersection,
the later strict-escape shell, and
\[
 \operatorname{dist}(c,M_0)|J_n(c)|\le25000
\]
for every physical shell point under the radius-four parameter
bound. They also prove the Hausdorff upper transfer assuming
a bound for the inverse tangents on all future first-escape
shells, and the converse transfer under an explicit disk
inclusion hypothesis. Maximum modulus and Koebe discharge the
remaining shell/contour and disk inclusions in the written proof
of IV.5.

Each \(\alpha_n\) is a uniformly computable positive algebraic
number: maximize \(1/|J_n(c)|\) over the real algebraic compact
contour \(|P_n(c)|^2=16\), on which the derivative never vanishes.
This is an effective real-algebraic optimization statement;
it does not presume an efficient algorithm.

The comparison IV.5 now yields a precise effective result:
\[
 \boxed{M\text{ computable as a compact metric set}
 \quad\Longleftrightarrow\quad
 (\alpha_n)\text{ converges effectively to zero}.}       \tag{IV.6}
\]
Here effective convergence means a total computable function
\(N(k)\) with \(\alpha_m\le2^{-k}\) for every \(m>N(k)\).
If that modulus exists, \(K_{N(k)}\) approximates M in Hausdorff
distance by at most \(25000\,2^{-k}\).
For a rational query point, its distance to \(K_{N(k)}\) is
uniformly computable by real algebraic optimization; the error
in the distance to M is at most the same Hausdorff bound.
Rational queries suffice for arbitrary computable query points
because distance to a nonempty set is 1-Lipschitz.

Conversely, if distance to M is computable, maximize it on the
uniformly computably compact semialgebraic \(K_n\) (or use a
finite metric net with the 1-Lipschitz error bound). This computes
\(h_n\). Since \(h_n\downarrow0\), search for a strict certified
\(h_n<2^{-k}/4\); that search terminates and IV.5 bounds every
later \(\alpha_m\) by \(2^{-k}\).

This is the exact link to the escape-time computability question
posed by Peter Hertling, *Is the Mandelbrot set computable?*,
Math. Logic Quarterly 51 (2005), 5--18,
DOI 10.1002/malq.200310124. The computability notion is the
distance function of the compact set, not BSS decidability of
exact membership or computability of the signed distance.
The effective comparison IV.6 is a written reduction, not a
formalized computable-analysis theorem or a resolution of
Hertling's question. In particular an explicit power-law
tangent lower bound with exponent \(p>1\) would imply BOTH
MLC and computability, while any effective vanishing modulus
(not necessarily summable) would already imply computability.

The square-summability bound \(\sum\alpha_n^2\le9\) from III
does not imply effective convergence. For example, a computable
enumeration of halting machines without repetition yields
a computable sequence which outputs \(2^{-e}\) when machine
number \(e\) first appears, and zero at stages with no output
(use at most one output per stage). Its square mass is bounded
by \(\sum_{e\ge0}4^{-e}\), and it tends to zero. A computable
tail modulus would decide the halting problem by checking all
stages before the cutoff for each \(e\). This countermodel
is to the inference from a finite energy budget to an effective
modulus, not to the actual quadratic contour estimates.

One concrete sufficient new target below full MLC is therefore:
prove an effective bound on \(\sup_{m>n}\alpha_m\), or even
eventual monotonicity of the exact computable \(\alpha_n\).
With eventual monotonicity a fixed finite exceptional cutoff
can be built into a modulus program and a strict-threshold
search terminates. Neither monotonicity nor an effective
modulus is claimed. To reach MLC, aim at a summable envelope
or the already established signed sparse-tree criterion.
The point of this duality is to distinguish the effective
escape-gap problem from the stronger summability problem.


## V. A rigorous positive-axis cubic tangent (and a negative-axis exponential bound)

The preceding global lower-tangent question must be separated
from mechanisms on the real escape ray. In particular the positive
parabolic cusp is not a quadratic-rate obstruction for the
minimum tangent. A direct finite transit argument gives the
stronger cubic order lower bound on this entire real slice.

Take \(c=1/4+s^2\), \(s>0\), and \(x_j=P_j(c)\). Assume
\(x_n=4\). Write \(y_j=x_j-1/2\),
\(d_j=x_{j+1}-x_j=y_j^2+s^2>0\), and \(t_j=J_j(c)>0\).
The orbit is increasing, so \(1/4<x_j\le4\) for \(j\le n\).
In particular \(s\le2\) and \(|y_j|\le4\).

### A. A saturated algebraic transit clock

Let \(g_s(y)=y/(s+|y|)\), which stays in \([-1,1]\).
For a step \(y'=y+y^2+s^2\) write \(d=y^2+s^2\).
The numerator of the gauge increment, over
\(D=(s+|y|)(s+|y'|)\), is
\[
 s(y'-y)+y'|y|-y|y'|\ \ge\ sd.
\]
The second term is nonnegative because \(y'\ge y\);
this includes the step across zero. With \(A=s+|y|\),
\[
 D\le A(A+d)\le A^2(1+A)\le14d,
\]
since \(d\le A^2\le2d\), and \(1+A\le7\).
Thus each step advances the gauge by at least \(s/14\).
Telescoping its bounded range yields
\[
 ns\le28.                                                \tag{V.1}
\]
No numerical escape time or asymptotic Fatou coordinate is used.

For \(s\le1/8\), introduce a second clock, the clipped ramp
\(R_s(y)=\max(-s,\min(s,y))\).
It begins at \(-s\) and ends at \(s\).
Every step is nonnegative and has ramp increment at most \(d_j\).
If the ramp increment is positive, then \(y_j<s\) and
\(y_j>-2s\): indeed \(y_j\ge-1/4\), and on this range
\(y\mapsto y+y^2\) is increasing; for \(y_j\le-2s\) one
has \(y_{j+1}\le-2s+5s^2\le-s\). Therefore a nonzero
ramp step has \(d_j\le5s^2\) and
\[
 0\le R_s(y_{j+1})-R_s(y_j)\le5s^2,\quad
 d_j[R_s(y_{j+1})-R_s(y_j)]\le25s^4.
\]
Telescoping the first inequality gives \(ns\ge2/5\).
Thus for \(n\ge224\) (so \(s\le1/8\) by V.1), the actual
positive-axis contour parameter has the explicit quadratic
parameter scale
\[
 \frac4{25n^2}\le c-1/4\le\frac{784}{n^2}.                 \tag{V.2}
\]

### B. A clipped reciprocal-increment proof of cubic tangent growth

The true orbit increments satisfy
\(d_{j+1}=(x_j+x_{j+1})d_j\).
Set \(q_j=x_jt_j/d_j\).
The earlier positive-ratio step gives
\(q_{j+1}\ge q_j+x_{j+1}/d_{j+1}\).
Since \(x_j,x_{j+1}\le4\) for \(j<n\), \(d_{j+1}\le8d_j\).
The weighted clipped-ramp bound therefore implies
\[
 R_s(y_{j+1})-R_s(y_j)
 \le800s^4\,x_{j+1}/d_{j+1}.
\]
Telescoping both inequalities, using \(q_0\ge0\), gives
\(2s\le800s^4q_n\).
At \(x_n=4\), \(d_n=12+c\ge12\). Consequently
\[
 s^3 J_n(c)\ge3/400,\qquad
 \boxed{J_n(c)\ge n^3/3000000\quad(n\ge224).}             \tag{V.3}
\]
This is an actual radius-four contour result, not a parameter
tangent on a hypothetical renormalization model. Constants are
very coarse. For the reverse order estimate, put \(u_j=t_j/d_j\);
the same recurrence gives
\(u_{j+1}\le u_j+1/d_{j+1}\), since \(2x_j\le x_j+x_{j+1}\).
As \(d_j\ge s^2\), \(u_n\le(n+1)/s^2\), and \(d_n\le16\).
V.2 implies \(J_n(c)\le200 n^3\) for \(n\ge224\).
Thus the written theorem gives genuinely matching cubic orders,
not just a one-sided bound with an unknown exponent.

For \(c\le-2\), induction gives \(P_j(c)\ge2\) for \(j\ge1\),
and \(J_1=2c+1\le-3\).
The actual recurrence \(J_{j+1}=2P_jJ_j+1\) then implies
\[
 \boxed{|J_n(c)|\ge3^n\quad(n\ge1,\ c\le-2).}              \tag{V.4}
\]
The two real contour points therefore cannot generate an
asymptotically subcubic minimum tangent. Any such minimum
must be off the real axis for sufficiently large depths
(the assertion is about a subcubic regime, not a proof that
the minimum always lies in it). The earlier Koebe distortion
on one raw inverse disk transfers these safe estimates to
the correctly lifted phase windows of angular size a fixed
constant times \(2^{-n}\) around the two real phases; it does
not control larger angular neighborhoods of a cusp or arbitrary
satellite sequences.

The new module PhaseLockedEscapeRealTransit.lean contains the
exact rational gauge and clipped-step inequalities, the actual
real recurrence and derivative, both clock bounds, the scaled
and matching cubic derivative bounds, the quadratic parameter
scale, and the negative-axis exponential bound. These are not new
MLC parameter cases; they remove the naive real cusp as a
possible quadratic-order bottleneck for the global tangent
target and give a genuinely dynamical calibration for
future complex cancellation estimates.

### V.3. Independent exact arithmetic certificate

Run `python contributions/phase_locked_escape_shells_20261210/check_real_transit.py`.
The checker uses outward-rounded integer interval arithmetic at scale
2^160 (no floating-point endpoint decisions) and exact rational
gauge tests. It independently checked 32,896 saturated-clock steps,
73,792 clipped-clock steps, and certified ten positive-real contour
brackets and corresponding derivative intervals through depth 4096.
Strict monotonicity in the positive parameter gives uniqueness of each
bracketed contour root. In particular at depth 4096 it encloses
the normalized gap in [9.85745444, 9.85745445] and the normalized
tangent in [0.19945960, 0.19945961]. These are finite certificates,
not claims of asymptotic constants or bounds on a complex global
minimum. The universal inequalities are addressed by the Lean module
and the written proof, not by extrapolating the table.
