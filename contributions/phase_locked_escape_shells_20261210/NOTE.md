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
