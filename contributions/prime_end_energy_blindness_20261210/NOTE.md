---
ledger: DIRECT_DECORATION_TRACE_WELDING_COMPACTNESS
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="prime-end-energy-blindness-20261210"></a>

# Boundary energy blindness and the logarithmic prime-end clock

- Target: DIRECT_DECORATION_TRACE_WELDING_COMPACTNESS (obstruction / alternative analytic observable)
- Scope: normalized univalent exterior charts of Jordan compacta; not a realization in the quadratic family.
- Status: written proof and Lean candidate; no ledger promotion.

## Claim

The concrete normalized analytic family below disproves the implication from strong coordinate trace convergence and Hausdorff convergence to continuity of a marked physical boundary evaluation.

## Evidence

### Construction and geometric proof

For n >= 2 take a=1/n, r=1-2^(-n), G_n(w)=w(1-r/w)^a on |w|>=1, with the principal power. The logarithmic lift L(u)=u+a Log(1-r exp(-u)) is holomorphic on a neighborhood of Re u>=0. Write q=r exp(-u). Since |q|<1, Re((1+q)/(1-q))=(1-|q|²)/|1-q|²>0. Thus Re L'(u)=Re(1+a q/(1-q))>1-a/2>0. Integration along a straight segment in the closed half-plane gives injectivity of L. Its period equivariance L(u+2πik)=L(u)+2πik and exp L(u)=G_n(exp u) give injectivity of G_n on the closed exterior. Its leading Laurent coefficient is 1; its derivative is nonzero. The unit circle maps to an analytic Jordan curve; G_n maps the exterior conformally onto the unbounded complementary component by the argument principle (or open mapping and properness). The polar angle of G_n(exp(iθ)) has strictly positive derivative Re L'(iθ), and increases by 2π on one revolution; the bounded complementary compactum K_n is star-shaped about zero.

At w=1, G_n(1)=(2^(-n))^(1/n)=1/2, exactly. At every other fixed boundary angle G_n(w)→w, and on the open exterior convergence is locally uniform. On the circle, 1/2 ≤ |G_n| ≤ 2^(1/n). Thus K_n contains the half-radius disk and is contained in the disk of radius 2^(1/n). The fixed-angle convergence and star-shapedness give Hausdorff convergence K_n→closed unit disk: for any ε choose a finite ε-net of unit directions excluding 1, use convergence of their corresponding boundary points and the radial segments to them, and use the outer radius bound for the reverse inclusion. Yet the retained prime-end mark 1/2 becomes an interior point of the limiting compactum. There is no uniformly convergent boundary subsequence, since the pointwise limit is discontinuous at 1.

## Vanishing strong energy

For j≥1 let d_j=-(-1)^j binom(a,j). Then d_1=a and (j+1)d_(j+1)=(j-a)d_j, so d_j≥0 and j d_j≤a by induction. Set b_k=d_(k+1) r^(k+1). The absolutely convergent binomial series yields G_n(w)=w-∑_(k≥0) b_k w^(-k) and ∑b_k=1-(1-r)^a=1/2. In particular (k+1)b_k≤a. The homogeneous H^(1/2) Fourier energy is
E_n=∑_(k≥1) k b_k² ≤ a∑b_k=1/(2n).
The constant coefficient b_0=ar also tends to zero, hence strong inhomogeneous H^(1/2) convergence to the identity. The exterior Dirichlet integral of G_n-id is π E_n (Lebesgue area normalization), by orthogonality and radial integration. No independent assertion about the physical KKL response operator follows.

## Logarithmic angular microscope

For β>0 set θ_n=2^(-β n). For 0≤θ≤1, r≥3/4, the triangle inequality and |1-r exp(-iθ)|≥max(1-r,r sin θ) give
(1/4)max(2^(-n),θ)≤|1-r exp(-iθ)|≤2max(2^(-n),θ).
The right-half-plane argument of the base has absolute value ≤π/2. Taking the nth root and using θ_n→0 gives
G_n(exp(iθ_n))→2^(-min(β,1)).
Thus varying-chart graph limits at the distinguished angular mark include every point of [1/2,1] (the endpoint 1 by closure). This is not the prime-end impression of any one G_n, nor an MLC counterexample.

## Candidate repair: dyadic square-root energy tightness

For finite S⊂positive integers, weighted Cauchy-Schwarz gives (∑_S |c_k|)^2 ≤ (∑_S k|c_k|²)(∑_S 1/k). On B_j=[2^j,2^(j+1))∩N, the harmonic sum is ≤1. Put T_J(c)=∑_(j≥J) sqrt(∑_(k∈B_j) k|c_k|²). Then the absolute coefficient tail beyond 2^J is at most T_J. Uniform T_J→0 plus bounded low coefficients implies subsequential uniform boundary convergence by diagonal extraction, with convergence at moving marked angles. When low coefficients converge along the entire sequence, so do the boundary maps uniformly. This is the familiar critical Besov summability mechanism, not a claimed new general embedding theorem.

For our family, liminf_n T_J(b)≥1/2 for every fixed J because b_k≤1/[n(k+1)] and the total mass is exactly 1/2. Even though E_n→0, energy is spread across scales in a way the unweighted aggregate misses. If the coefficient band 1≤k≤N carries mass at least 1/4, then 1/16≤E_n(1+log N)≤(1+log N)/(2n), so log N≥n/8-1.

## Boundary

### Interface to LOOPS

The proposed new task is to derive uniform dyadic-tail tightness for genuine normalized physical coordinate readouts of the contact-closed carriers, or else retain scale-resolved logarithmic clocks and prove their admissibility and compatibility under the source-defined immersion, transport and welding compositions. Neither route is established here. A physical embedding is not a response operator; the counterexample only excludes an inference from strong coordinate trace convergence alone to marked physical compactness. In particular this does not disprove DIRECT_DECORATION_TRACE_WELDING_COMPACTNESS or H3_COERCIVITY, or imply anything about the truth of MLC.

Distinction from earlier archive work: weak_welding_graph_compactification_20260725.md concerns weak-operator composition; dyadic_bottcher_external_trace_isometry_20260725.md concerns intrinsic scalar trace norms. The present example has strong coordinate trace convergence, analytic Jordan boundaries, a fixed macroscopic inradius, normalized capacity, and a lost physical mark.

## Dependencies

Classical complex analysis, binomial series, Cauchy-Schwarz, and the listed intrinsic and weak-operator archive distinctions. No open ledger claim is assumed.

## Attribution

Matthew Robert Wesney: archive stewardship. OpenAI GPT-6.2: candidate construction and formalization.

## Verification boundary

The independent rational regression check_exact.py checks finite coefficient recurrences, exact mass enclosures, energy bounds and block Cauchy-Schwarz. This is not a proof of convergence or univalence. The Lean candidate targets the actual analytic maps and key coefficient inequalities. The geometric Hausdorff/graph-limit and infinite-tail arguments are written proofs rather than claimed kernel theorems. No local Lean binary or shell network is available; compilation and axiom auditing must be checked on CI. No independent human referee or exhaustive priority search has been conducted. This is a research candidate, not a verified closure.

Lean source: formalization/weighted/PrimeEndEnergyBlindness.lean. The independent local rational regression passed for 1,008 coefficients and 39 dyadic bands (n=2,...,7). The Lean file is a proof candidate pending kernel verification.


## Spectral clock continuation (2026-12-11)

See [SPECTRAL_CLOCK.md](SPECTRAL_CLOCK.md) for the exact all-cutoff Abel comparison, dyadic mass law, sharp energy conservation identity and renormalized energy profile, plus a general phase-independent sharp-cutoff/Abel inequality. The 35-theorem checkpoint 0ed470a9eeec73c8d447673cba5735b66491e085 completed its weighted Lean build successfully (run 48769154651); its axiom audit was cancelled by the newer head. The later proof declarations remain subject to final-head CI. Independent local exact rational checks passed for 2,115 coefficients, 107 Abel cutoffs, 56 dyadic profiles and 56 energy-clock estimates; see check_spectral_clock.py. The limiting interpretations in the note are written consequences rather than kernel statements. No change to the ledger or the stated scope.
