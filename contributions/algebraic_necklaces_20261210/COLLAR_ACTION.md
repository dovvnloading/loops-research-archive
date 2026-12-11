# Vanishing collar action and the linear necklace theorem

**Status:** further partial result on H4_RIGIDITY, same contribution. Actual polynomial, escape, physical area-limit and metric-chain statements have Lean sources in NecklaceCollarAction.lean. The complex-analysis comparison (uniformization, subharmonic disk mean, injective change of variables and circular integration) is a written proof and is not claimed to be fully formalized. No MLC claim.

## 1. A different scale law

Use the notation P_n, d=2^(n-1), Ψ_n of NOTE.md. For R≥2 put K_n(R)={c:|P_n(c)|≤R}, and define the real physical area budget

    E_n = area(K_n(6) \ K_n(2)).

This is a semialgebraic area of the actual quadratic parameter polynomials, not an abstract width or a guessed model. **E_n→0 unconditionally.** It may tend slowly; no rate is assumed.

Proof: if |P_n|>2 then |c|≤|P_n| (use the large-parameter induction from NOTE.md if |c|≥2). If a=|P_n|>2, then at all future steps z=|P_(n+k)|≥a and

    |P_(n+k+1)| ≥ z²-|c| ≥ z²-z
                    = z+z(z−2) ≥ z+(a−2).

Hence |P_(n+k)|≥a+k(a−2). It follows that the K_n(R) are nested compact sets decreasing to M for every R≥2. In particular K_n(6)\M decrease to the empty set and are contained in the disk |c|≤6. Continuity from above for finite Lebesgue measure gives area(K_n(6)\M)→0. Since M⊆K_n(2), E_n is bounded by this decreasing remainder. No assumption about the area of M or its boundary is made.

Lean: critical_escape_growth, mem_M_iff_bounded, filled_antitone, filled_inter_eq_M, outer_remainder_area_tendsto, collar_volume_tendsto, collar_area_tendsto.

## 2. Actual conformal collar, not a global boundary estimate

Set r=1/(4d). For each w on the unit circle, the open disk D(w,r) lies in the extension domain of Ψ_n, since (1−r)^d≥3/4>1/2. For z in that disk,

    3 ≤ |P_n(Ψ_n(z))| = 4|z|^d ≤ 16/3 < 6.

This uses the safe collar power inequalities of the first module. Consequently the entire union U of these disks maps injectively into K_n(6)\K_n(2), even if the boundary of M is not locally connected. The theorem collar_disk_image formalizes the physical readout and the precise disk inclusion, conditional only on the stated polynomial identity.

For every w on the unit circle, the disk mean inequality for the subharmonic function |Ψ'_n|² gives

    |Ψ'_n(w)|² ≤ (π r²)^(-1) ∫_(D(w,r)) |Ψ'_n(z)|² dA(z).

Since Ψ_n is univalent on U, its planar Jacobian is |Ψ'_n|². Change of variables on U bounds ∫_U |Ψ'_n|² by E_n. This already improves the previous bound |Ψ'_n|≤32d to

    sup_(|w|=1) |Ψ'_n(w)| ≤ 4d sqrt(E_n/π) = o(d).

No uniform continuity of the true exterior inverse is used in this estimate.

## 3. A stronger global action inequality

Write F_n(θ)=Ψ_n(exp(iθ)), using radians. Integrate the disk mean inequality in θ and apply Tonelli (nonnegative integrand). For any z in U, the set of θ with |e^(iθ)−z|<r has angular measure at most 2πr: z≠0, and
|e^(iθ)−z/|z|| ≤ |e^(iθ)−z|+||z|−1|<2r. For angular distance α∈[0,π], chord length is 2sin(α/2)≥2α/π, so α<πr. Thus

    ∫_0^(2π) |F'_n(θ)|² dθ
       ≤ (2/r) ∫_U |Ψ'_n|² dA
       ≤ 8d E_n.

Partition the circle into d closed elementary arcs I_j of angular length ℓ=2π/d (endpoints may overlap but have zero angular measure). Let D_j=diam F_n(I_j). The fundamental theorem of calculus followed by Cauchy–Schwarz gives D_j²≤ℓ∫_(I_j)|F'_n|². Summing yields the **vanishing collar action theorem**

    Σ_(j=0)^(d−1) D_j² ≤ 16π E_n → 0.

This controls whole physical arc diameters, not just differences of sampled endpoints. It is stronger than pointwise microscopic shrinkage and is independent of MLC. The same argument for any connected angular window of k elementary arcs, 1≤k≤d, gives

    diam(F_n(window))² ≤ 16π k E_n.

For pairwise interior-disjoint such windows (each using at most k arcs), the sum of their squared diameters has the same upper bound 16π k E_n. In particular the number of disjoint windows of diameter at least ε is at most 16π k E_n/ε². The physical area-to-action estimate is the written classical-analytic step; no kernel validation of this step is asserted.

## 4. Linear sampling suffices

Define the new, simpler integer polynomial

    B_n(c)=P_n(c)−4.

It has degree d. The d distinct roots are b_(n,j)=Ψ_n(exp(2π i j/d)), j=0,…,d−1. Indeed these points satisfy P_n=4, and injectivity gives d distinct points. Thus a single target value suffices. Each angular point can be approximated by an endpoint of an elementary arc with input error ≤2π/d and output error ≤sqrt(16π E_n). Both tend to zero. The VanishingMesh premise of the previous metric lemma is therefore proved in the written geometry with just d samples rather than d².

Consequently the original within-level and cross-level equivalent MLC criteria remain equivalent with B_n in place of A_n and d in place of d². There is an exponential reduction of sample count at each critical-orbit depth. There is no new assumption of local connectivity in the proof of mesh shrinkage.

For a sharper interpretation, a non-MLC witness must have a fixed physical separation ε>0 at arbitrarily late levels inside angular windows of vanishing angular size. Such a window, if it uses k elementary arcs, necessarily satisfies

    k E_n ≥ ε²/(16π).

Therefore k→∞, but k/d→0 for a subsequence of short-window witnesses. In particular no bounded number of consecutive roots can witness MLC failure. More generally every sequence K_n of allowable window sizes with K_n E_n→0 gives uniform shrinking in all positions, and all continuous arcs within those windows shrink too. This is a concrete mesoscopic scale exclusion, not a proof that every o(d) window shrinks.

Lean: linear_root_iff, linear_monic_degree, chain_length_le, chain_energy_le, mesoscopic_exclusion. The latter two establish the discrete metric implication for sampled endpoints, once a physical energy budget is supplied. The stronger continuous-arc assertion follows from the written angular integral proof above.

## 5. A finite algebraic area oracle

Each E_n is the area of a bounded set defined by rational polynomial inequalities in x=Re c and y=Im c, namely 4<|P_n(x+iy)|²≤36. A rational square grid on [-6,6]², with certified polynomial interval evaluation, gives inner and outer rational area bounds. Refine the grid: points away from the two algebraic level curves are eventually decided; each level curve has planar area zero (nonzero real polynomial zero set, by Fubini). Thus for any fixed n the two area bounds converge to E_n. This gives, for example, a terminating finite procedure to obtain U_n≥E_n with U_n−E_n≤1/n. No efficient runtime or general implementation is claimed.

Choose

    K_n = min(d, floor(1/sqrt(U_n+1/n))).

Then K_n→∞ and K_n E_n≤sqrt(U_n+1/n)→0. The theorem supplies a computable, growing window size whose oscillations vanish unconditionally. This does not assert K_n comparable to d; that stronger estimate would be a new theorem. No numerical extrapolation is used.

## 6. Scrutiny and exact scope

* The area convergence uses nested bounded actual sublevels, not area convergence inferred from pictures or Hausdorff convergence.
* Disk mean is on a genuinely univalent extended collar, not on the unknown true boundary.
* The Jacobian step needs injectivity on the union of disks; it is guaranteed by the common conformal extension from NOTE.md, not by separately chosen local charts.
* The action bounds squared arc diameters. Vanishing squared action alone does not imply a uniform boundary modulus: the bounded needle from NOTE.md, sampled at sufficiently fine scales, has this property too.
* The remaining MLC problem concerns mesoscopic windows with k growing at least on the reciprocal collar-area scale. No control of those windows, no priority claim and no ledger promotion.

Classical inputs beyond NOTE.md: subharmonic mean-value inequality for |holomorphic derivative|² (or analytic disk mean + Cauchy–Schwarz), planar injective change of variables, Tonelli, fundamental theorem of calculus, Cauchy–Schwarz, and continuity from above for Lebesgue measure. The last and the discrete inequality are formalized in Lean; the others are used here in the explicitly stated classical bridge. Mathlib's corresponding Jacobian interface is MeasureTheory.Function.Jacobian.lintegral_abs_det_fderiv_eq_addHaar_image. No independent human review and no claim of local Lean compilation. This is an author-side mathematical proof pending kernel verification of the new module and specialist scrutiny of the analytic bridge.


## 7. The cross-scale strengthening: one area bank for every level

The above proof in fact uses only the tighter physical collar

    T_n = {c : 3 ≤ |P_n(c)| ≤ 16/3},    e_n = area(T_n).

It contains every disk image, by the exact lower and upper power bounds. **These collars are pairwise disjoint across all distinct n.** If |P_n(c)|≥3 then |c|≤|P_n(c)| and the next value has modulus at least |P_n(c)|²−|P_n(c)|≥6>16/3. Since subsequent moduli strictly increase, no later collar can contain the same parameter. All T_n are contained in the disk |c|≤16/3. Thus

    Σ_(n≥1) e_n ≤ π(16/3)² = 256π/9.

This needs no assumption about the actual area or regularity of M. It is stronger than the mere convergence E_n→0 of Section 1. Using e_n in the same analytic estimate gives the unconditional **summable collar action law**:

    Σ_(n≥1) Σ_(j=0)^(d_n−1) diam(Ψ_n(I_(n,j)))²
       ≤ 16π Σ_(n≥1) e_n ≤ 4096π²/9.

In particular, for any selection of distinct levels n and one physical excursion of diameter at least ε>0 in a window of k_n≥1 elementary arcs at that level,

    ε² Σ_(selected n) 1/k_n ≤ 4096π²/9.

This follows from the window inequality ε²≤16π k_n e_n, by summing. It is a genuine multiscale restriction on the form of any persistent macroscopic excursions. For fixed K there can be only finitely many levels with such a window of k≤K, at most 4096π² K/(9ε²). More strongly, if k_n≤L n at a collection of levels, with L>0 fixed, those levels have a convergent sum of reciprocal indices and hence natural density zero. Indeed for a subset S of positive integers with Σ_(n∈S)1/n finite, the count |S∩[m,N]|/N is bounded by the reciprocal tail starting at m; then first take N→∞ and then m→∞.

No claim that the bad windows have k_n≤Ln is made; much wider mesoscopic windows remain possible. The action law alone does not establish a uniform angular modulus.

Lean: tight_collar_disk_image, tight_collar_closed, escape_three_six, tight_collar_disjoint_of_lt, tight_collar_pairwise, tight_collar_subset_ball, tight_volume_sum_bound, tight_area_sum_bound, reciprocal_width_budget. The finite real area bank and the reciprocal-width inequality conditional on the window charges are explicit Lean statements. The analytic charge connecting physical arc diameters to that bank is the written Section 3 proof. Countable summation and density interpretation are written corollaries of the finite inequalities.


## 8. Formalized Jacobian bridge and executable finite area oracle

The further Lean declarations complex_mul_det and holomorphic_image_area use the actual real determinant of multiplication by a complex number, the complex-to-real derivative, and Mathlib's injective change-of-variables theorem. The union of the sampling disks is defined as collarSource. The declarations collar_source_image, collar_source_energy and collar_source_total_energy charge the complex derivative's squared norm, integrated over that genuine disk union, to the finite physical area bank, for any injective holomorphic map satisfying the exact critical-polynomial readout. Thus the Jacobian part of the analytical bridge now has an explicit Lean proof source; the existence of the normalized conformal coordinates, disk-mean estimate, angular Tonelli step and continuous-arc diameter step still require the written classical argument. These new declarations are subject to the actual CI verdict.

The included script check_collar_area.py implements exact rational interval arithmetic on a finite dyadic square partition of [-6,6]^2. Each box is certified entirely inside, entirely outside, or undecided for the squared-modulus interval [9,256/9]. Only undecided boxes contribute to the uncertainty. Earlier certified escape above 16/3 is a safe rejection by the actual monotone escape theorem. Since the two boundary curves are zero sets of nonzero real polynomials, they have zero planar measure. Interval evaluation converges pointwise off those curves as box size tends to zero, so the refinement loop terminates for any fixed positive rational tolerance (no uniform complexity claim).

Local execution passed six exact area enclosures at depth 10, the inclusion of each refined enclosure in its depth-9 predecessor, and 2401 exact parameter-point no-revisit regressions across eight levels. The exact bounds were:

| level | rational lower | rational upper |
|---|---:|---:|
| 1 | 994599/16384 | 1007397/16384 |
| 2 | 28863/4096 | 62487/8192 |
| 3 | 26181/16384 | 71883/32768 |
| 4 | 3177/8192 | 35847/32768 |
| 5 | 81/4096 | 855/1024 |
| 6 | 9/8192 | 29781/32768 |

The widening later intervals reflect limited grid resolution, not a claim of nonmonotone true area. The algorithm applies directly to the tighter e_n in Section 7. The exact finite checks are independent regressions, not a substitute for the all-level proof or the Lean kernel.
