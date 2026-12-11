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
