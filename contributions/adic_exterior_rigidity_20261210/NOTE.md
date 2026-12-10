---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="adic-exterior-rigidity-20261210"></a>

# The arithmetic shadow of the exterior parameter coordinate

This is an independent arithmetic/complex-analysis direction, not an attempt to close one of the existing marked-width, Thurston compression, or persistent-join routes. The target is a proposed exact algebraic exterior-coordinate replacement for H4, not H4 itself. The contribution is the sharp dyadic staircase for the logarithmic derivative, its exact Gauss-norm profile, and a resulting obstruction to algebraic uniformization. Literature priority is not claimed.

## Claim

**Referee review:** [REFEREE.md](REFEREE.md) records a separate proof audit, new exact companion-trace and labelled-assignment tests, classical input checks, remaining formalization obligations and the merge gate. The expanded formal Gauss nonrelation candidate is in `formalization/weighted/QuadraticExteriorGauss.lean`; kernel status must be established independently. The original four quadratic modules passed the complete build and transitive axiom audit at revision d59db0ca88ba3963ec09492ac77909d50b39e50b ([CI](https://github.com/dovvnloading/loops-research-archive/actions/runs/48613706163)); see REFEREE §8.

**Follow-up:** [The full binary digit law and harmonic-measure moment spectrum](DIGIT_LAW.md) strengthens the staircase to an exact valuation at every positive index, with a complete written arithmetic proof, three additional Lean modules, and an executed independent 4,095-index audit. See the follow-up's verification boundary. A further [prime-power Multibrot classification](PRIME_POWER_LAW.md) proves the exact digit valuation and leading residue for every prime-power degree by a separate written finite-field argument; that generalization has not yet been Lean-formalized.

Write P_0(c)=0, P_(n+1)(c)=P_n(c)^2+c and let Phi be the normalized exterior conformal map of the actual Mandelbrot set, with Phi(c)/c tending to 1 at infinity. Put t=1/c, H(t)=t Phi(1/t), and

    F(t) = t H'(t)/H(t) = sum_(k>=1) a_k t^k.

For every n>=1, with g_n=2^n-1,

    |a_(g_n)|_2 = 2^n,
    |a_k|_2 <= 2^n whenever g_n <= k < g_(n+1).

Thus for every 0<r<1, the Gauss norm of this actual rational-coefficient germ in the 2-adic coefficient metric is exactly

    ||F||_r = max_(n>=1) 2^n r^(2^n-1).

The radius of convergence in the 2-adic coefficient metric is exactly 1, its coefficients are unbounded there, and the germ F is transcendental over Q(t) and C(t). In particular neither the actual exterior map nor its inverse is algebraic. This is an obstruction to replacing exact exterior geometry by an algebraic chart even as a germ at infinity; it is not a local-connectivity conclusion.

## Evidence

### 1. Exact reciprocal orbit polynomials

For m>=0 let R_m(t)=t^(2^m)P_(m+1)(1/t). They are integer polynomials with constant term 1 and satisfy

    R_0=1, R_(m+1)=R_m^2+t^(2^(m+1)-1).

In the formal integer power series ring, let J_m=tR'_m/R_m. The division is valid integrally since the denominator has constant coefficient 1. Set h=2^(m+1)-1. Differentiating the recurrence and putting over a common denominator yields

    J_(m+1)-2J_m =
      t^h (h R_m-2t R'_m)/(R_m R_(m+1)).               (1)

The series after t^h has constant coefficient h, an odd integer. Consequently all coefficients of J_(m+1) below h are exactly twice the old coefficients, while its coefficient at h is twice the old one plus h.

Let A_m=J_m/2^m. For every k, the coefficient [t^k]A_m is eventually exactly constant: all later steps have first new degree strictly greater than k. Define a_k to be that stable value. If h=2^n-1, it first stabilizes by m=n. Its numerator over 2^n is odd, so |a_h|_2=2^n. If h<=k<2^(n+1)-1, the same stage gives an integer numerator over 2^n, so |a_k|_2<=2^n. Also a_0=0. In particular |a_k|_2<=k+1.

### 2. Identification with the genuine exterior germ

The classical Douady–Hubbard uniformization satisfies Phi(c)=lim P_(m+1)(c)^(1/2^m), with the branch normalized at infinity. In a fixed sufficiently small complex disk around t=0, the normalized roots H_m=R_m^(1/2^m) are well-defined with H_m(0)=1, and converge locally uniformly to H. Here one may either use the classical exterior construction or see normal convergence directly: R_(m+1)/R_m^2=1+t^(2^(m+1)-1)/R_m^2, the corresponding logarithm is uniformly tiny on a sufficiently small disk, and the normalized logarithm differences telescope. For example, if |c|>=4, |P_(m+1)(c)| grows at least geometrically and |c/P_(m+1)(c)^2|<=1/4; the logarithms of 1+c/P_(m+1)(c)^2 are uniformly bounded, and the normalizing weights 2^(-m-1) are summable. The resulting holomorphic logarithm is the normalized exterior branch, by the classical escape-rate identification. Local uniform convergence and the Cauchy formula give convergence of logarithmic derivatives and Taylor coefficients on a smaller disk. Since tH'_m/H_m=A_m, their eventually constant coefficients are exactly the coefficients of F. Equivalently F=1-c Phi'(c)/Phi(c). These statements concern the actual exterior conformal map, with no assumption of boundary continuity.

### 3. Exact non-Archimedean envelope

For 0<r<1 the upper bound k+1 makes |a_k|_2 r^k tend to zero. Each positive k lies in a unique band [2^n-1,2^(n+1)-1), and its weighted norm is at most the value at the first index of that band. The latter value is attained. This proves the exact maximum formula, not just an asymptotic. It also proves the radius is at least 1, while the unbounded subsequence gives radius at most 1 (or use the explicit nth-root limit along 2^n-1).

In fact for r close to 1 the envelope grows like 1/(-log r), up to fixed positive constants: write s=-log r and choose a dyadic 2^n in [1/s,2/s). Then 2^n exp(-s(2^n-1)) >= e^(-2)/s. The upper bound follows from x e^(-sx)<=1/(es). The exact staircase formula is more informative than this asymptotic.

### 4. Algebraicity obstruction

For clarity here is the complete elementary Gauss argument. For convergent power series with weighted coefficients tending to zero, the weighted Gauss norm is multiplicative. For two nonzero series, choose the least index attaining the maximum for each. At the sum of those indices their product coefficient has one strictly dominant summand: in any other pair at least one index is smaller than its chosen least maximizing index, and the other term cannot exceed its maximum. The ultrametric inequality gives equality for that coefficient. All other coefficients satisfy the upper product bound by the same inequality. This also covers arbitrary real radii r in (0,1). A zero series has norm zero.

Suppose a nonzero polynomial relation sum_(j=0)^d b_j(t) F(t)^j=0 with b_j in Q[t] and b_d !=0 held. The case d=0 is impossible. For r in [1/2,1), all ||b_j||_r are bounded above by a finite B. A fixed nonzero coefficient of b_d gives a positive lower bound b for ||b_d||_r on this interval. By the exact spikes, ||F||_r is unbounded as r increases to 1: for every n, its norm is at least 2^n r^(2^n-1). Choose r with ||F||_r>max(1,B/b). Multiplicativity makes the top term norm at least b||F||_r^d, strictly bigger than every lower term norm, which is at most B||F||_r^(d-1). An ultrametric sum with one strictly dominating term cannot be zero. Contradiction.

Algebraicity over C(t) would imply algebraicity over Q(t) here: after clearing denominators an alleged relation has finitely many monomials t^i F^j, all with rational coefficient sequences. A nonzero complex linear dependence among finitely many such vectors gives a nonzero rational dependence, by finite-dimensional rational row reduction (the span of the infinitely many coefficient rows has a finite rational basis). The contradiction transfers. If Phi were algebraic, so would H, its derivative, and its logarithmic derivative in characteristic zero, contradicting F. Algebraicity of the inverse germ would give a polynomial relation for Phi by swapping the coordinates.

### 5. Formal and finite evidence

The Lean source formalizes the all-horizon reciprocal orbit-polynomial evaluation identity, integer logarithmic-derivative step identity, coefficient stabilization, odd numerator, sharp 2-adic norm spikes and band bounds, and pointwise weighted-envelope dominance. The proof of the analytic germ identification and the final Gauss-norm algebraicity argument above are written mathematics, not yet a kernel-checked analytic bridge. This distinction is intentional.

- `formalization/weighted/QuadraticExteriorArithmetic.lean`
- `check_adic_exterior.py`: independent integer recurrence audit through ten stages and degree 1023; four finite rational-radius envelopes. Run from the repository root.

Validation: the local chat runtime has no Lean/lake installation, so kernel verification was obtained from repository CI. The four quadratic modules passed the full weighted build and transitive axiom audit at d59db0ca88ba3963ec09492ac77909d50b39e50b. The final integrated packet and the additional formalization candidates have separate verification gates. No trust escape or new project premise is introduced.

### 6. Why this could matter (and why it may not)

The interesting object is not the magnitude of complex Laurent coefficients; it is the dyadic valuation of the normalized logarithmic derivative, which exposes a rigid clock at exponentially sparse degrees. It connects critical-return algebra, exterior conformal geometry and a second absolute value on the same coefficient field. This suggests testing approximation frameworks against the exact weighted norm rather than only finite complex error.

However, a transcendental uniformization can perfectly well have a continuous boundary extension (for example, exp of a small analytic perturbation of the disk map). No conclusion about local connectivity follows merely from this obstruction. A new bridge from the arithmetic shadow to a complex boundary modulus would be needed. The exact norm profile is retained independently of that ambition.

## Dependencies

- H4_RIGIDITY (target only, not consumed as a premise).
- Existing archive `QuadraticCriticalTransversality.lean` for the actual quadratic orbit definition.
- Douady–Hubbard exterior uniformization, classical connectedness theorem and escape-rate construction; A. Douady and J. H. Hubbard, Étude dynamique des polynômes complexes, Orsay notes (1984–85), Exposé VIII. See also Bielefeld, Fisher and von Haeseler, Computing the Laurent Series of the Map Psi, Advances in Applied Mathematics 14 (1993), 25–38, DOI 10.1006/aama.1993.1002.
- Elementary formal differentiation, power-series inversion at constant term one, and the non-Archimedean inequality. The weighted Gauss multiplicativity argument is supplied in full above.

## Boundary

The result rules out an exact algebraic exterior-coordinate substitute; it does not rule out approximate algebraic charts, nonalgebraic finite response states, other H4 routes, or MLC itself. It supplies no new MLC case. It is not a proof of H4 or any of H1–H3. The full analytic bridge and complex transcendence conclusion have written proofs but are not yet formalized in Lean. The arithmetic core has passed kernel verification at the recorded revision; the new rational Gauss nonrelation formalization candidate has a separate verification gate. No ledger status should change.

## Attribution

Prior work on dyadic denominators of exterior-map and inverse-map coefficients includes Bielefeld–Fisher–von Haeseler (1993) and Beretta et al., On Benford's Law and the Coefficients of the Riemann Mapping Function for the Exterior of the Mandelbrot Set, Fractal and Fractional 6 (2022), 534, DOI 10.3390/fractalfract6100534. The archive's own Laurent-area-tail barrier concerns complex coefficient magnitudes, not this logarithmic-derivative valuation staircase. These sources are related context, not evidence of literature priority. The specific sharp clock, envelope and arithmetic obstruction are derived here; a targeted search did not establish their novelty outside the archive. Released under the repository CC0 terms.
