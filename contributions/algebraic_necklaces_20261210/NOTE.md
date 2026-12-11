---
ledger: H4_RIGIDITY
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="algebraic-necklaces-20261210"></a>

# Algebraic necklaces: a phase-locked, finite-root reformulation of MLC

## Claim

Let P_n(c)=f_c^n(0), n≥1, and d_n=2^(n-1). Form the integer polynomial

    A_n(c)=P_n(c)^(d_n)-4^(d_n).

Its d_n² simple roots form one canonically oriented cyclic necklace on the analytic level curve |P_n|=4. Label the roots by increasing exterior angle of that finite lemniscate, starting at the unique positive real root. No landing map of the Mandelbrot set is used to define these labels.

The following two conditions are each equivalent to MLC:

* Within-level condition: for every ε>0 there are δ>0 and N such that, at every n≥N, any two necklace labels at circular angular distance less than δ have physical distance less than ε.
* Cross-level condition: the same quantifiers, with the two roots allowed to belong to any two levels n,m≥N.

The new quantitative interfaces are a uniform complex phase correction at escape radius four and a uniform interpolation bound for the d_n² samples. The Lean module formalizes actual orbit algebra, root degree and bounds, the convergent complex log correction with explicit tail, safe collar powers, metric sampling and cross-level uniform limits, and a bounded-needle negative control. The complex-analytic conformal identification and circle interpolation in this note are written proofs using the classical inputs below, not claimed as kernel-checked. This is an independent reduction, not a proof of the required uniform oscillation estimate.

## Evidence

### 1. Actual finite exterior uniformizations

Write M={c : the critical orbit is bounded}. Use the classical Douady–Hubbard facts that M is a compact connected full continuum, that |P_n(c)|≤2 for c in M, and that the normalized parameter exterior map Φ:C\M→{|w|>1} has log|Φ(c)|=lim_{j→∞} 2^(1-j) log|P_j(c)|. Write Ψ=Φ^(-1). No boundary extension is assumed.

Each P_n is monic of degree d_n and all of its roots belong to M: if P_n(c)=0, the critical orbit returns to zero and is periodic. For R>2 every component U of {|P_n|<R} contains a root. Indeed U is bounded, its boundary has |P_n|=R, and if it has no zero then 1/P_n is holomorphic on U and continuous on its compact closure, with maximum modulus 1/R on the boundary, contradicting |P_n|<R. All roots lie in the connected set M within the strict sublevel, so there is only one component. Its closure equals {|P_n|≤R}, by the open mapping theorem. At R=2 use the nested compact connected intersection as R decreases to 2. The closed sublevels are full: any bounded component of {|P_n|>R} contradicts the maximum modulus principle applied to P_n on its closure. There is one unbounded component since P_n is proper and all sufficiently large c belong to it.

Consequently the exterior of each closed sublevel is simply connected on the sphere, and has a normalized conformal inverse Ψ_(n,R) from {|w|>1}, fixing infinity with positive leading coefficient. Its image is the exterior of the filled sublevel. For fixed n,R, all cluster points of Ψ_(n,R) as |w| decreases to one are on the level |P_n|=R: the images remain bounded (otherwise the normalized inverse at infinity would force |w|→∞), and an interior exterior-domain cluster point would contradict continuity of the conformal inverse. Thus |P_n(Ψ_(n,R)(w))|→R uniformly as |w|↓1. The function

    Q(w)=P_n(Ψ_(n,R)(w))/w^d_n

is holomorphic and nonzero on the exterior including infinity. Its logarithmic modulus is harmonic and tends uniformly to log R at the circle. The maximum principle, including infinity as an interior point, makes it constant. By the open mapping theorem Q is constant; positivity of the leading coefficient forces Q=R. Therefore

    P_n(Ψ_(n,R)(w))=R w^d_n,     Ψ_(n,R)(w) ~ R^(1/d_n) w.

Set Ψ_n=Ψ_(n,4). The uniqueness of the normalized root coordinate gives Ψ_n(w)=Ψ_(n,2)(2^(1/d_n)w) on |w|>1, by the polynomial identity above (the two normalized d_n-th roots agree on their common exterior, first near infinity). Thus Ψ_n extends univalently to |w|>2^(-1/d_n). In particular its unit-circle image is an analytic Jordan curve and P_n has no critical point there. Its positive real start is canonical: Ψ_n commutes with conjugation by normalized uniqueness, and Ψ_n(r) is positive for real r≥1 by continuity from infinity and the absence of zero in the exterior; P_n is strictly increasing on the positive real axis.

For t_j=exp(2π i j/d_n²), 0≤j<d_n², the distinct points a_(n,j)=Ψ_n(t_j) satisfy A_n=0; they exhaust all roots by the degree. These are genuinely algebraic numbers. One can define their order by traversing the smooth Jordan level |P_n|=4 once counterclockwise from its positive real start. It is not the order of the argument of the physical parameter c. Exact real-algebraic isolation plus orientation/continuation on this real-algebraic curve is one possible labeling procedure; no such general-purpose solver is supplied here.

Lean: necklace_root_iff, necklace_monic_degree, necklace_root_norm, necklace_parameter_bound. Existence, simplicity and ordering of the actual roots use the written conformal argument above.

### 2. The complex phase lock, not merely an escape-rate estimate

For |P_n(c)|≥4 we have |c|≤|P_n(c)|. If |c|≥2 this follows inductively from |z²+c|≥|z|²−|c|≥|z| for |z|≥|c|≥2; otherwise it is immediate. At every subsequent time |P_(n+k)|≥4 and |P_(n+k+1)|≥3|P_(n+k)|. Define

    ell_k(c)=Log(1+c/P_(n+k)(c)^2),   k≥0,

with the principal logarithm. Its argument is in the disk of radius 1/4 about 1. In particular |ell_k|≤3/8 by the bound |Log(1+u)|≤(3/2)|u| for |u|≤1/2 (also in Mathlib Complex.LogBounds). Define

    L_n(c)=Σ_(k≥0) 2^(-k-1) ell_k(c).

This series converges uniformly on |P_n|≥4, is holomorphic on the open exterior, and |L_n|≤3/8. After K terms the error is ≤(3/8)2^(-K). The exact identity, without choosing roots of individual orbit values, is

    P_(n+K) = P_n^(2^K) exp(2^K Σ_(k<K) 2^(-k-1) ell_k).

Take absolute values and normalized logarithms. On |w|≥1, put c=Ψ_n(w), so P_n(c)=4w^d_n. The resulting modulus identity is

    |Φ(Ψ_n(w))|=|w| exp((log 4+Re L_n(Ψ_n(w)))/d_n).

Both holomorphic functions Φ(Ψ_n(w)) and w exp((log 4+L_n(Ψ_n(w)))/d_n) have that modulus on |w|>1. Their quotient is a constant of modulus one, and their positive leading coefficient at infinity fixes it to one (L_n→0 there by the series and the finite orbit bounds). By continuity the identity holds on the unit circle as well, since Ψ_n(circle) lies strictly outside M. Hence the phase lock is

    Φ(Ψ_n(w)) = w exp((log 4+L_n(Ψ_n(w)))/d_n).
    |log(Φ(Ψ_n(w))/w)| ≤ (log 4+3/8)/d_n

where the logarithm on the second line is the explicitly chosen analytic logarithm from the first line, not a claim about every logarithm branch. In particular

    |Φ(Ψ_n(w)) - w| ≤ |w| (exp((log 4+3/8)/d_n)-1).

The radial and angular errors both tend uniformly to zero on any compact annulus 1≤|w|≤B. This addresses a serious potential defect: a radial Green-function error alone does not align phases and does not imply boundary convergence. It also gives Ψ_n→Ψ locally uniformly on |w|>1 without assuming MLC, since Ψ is continuous in its open domain. It is not a uniform physical-distance bound near the circle.

Lean: quadratic_lower, parameter_le_orbit, parameter_le_of_four, escape_step_three, escape_tail_four, escape_log_argument_bound, phase_term_bound, phase_term_exp, exponential_ledger, phase_clock_succ, phase_clock_step, phase_clock_tail, phase_clock_limit, actual_phase_correction. The use of Φ and the holomorphic quotient identification are classical written analysis.

### 3. A mesh that cannot conceal narrow excursions

Use δ_n=1/(4d_n). The elementary Bernoulli lower bound (1−δ_n)^d_n≥3/4 and (1+δ_n)^d_n≤4/3 follow respectively from (1−x)^d≥1−dx and (1+x)^d(1−x)^d≤1. Thus every complex disk of radius δ_n about a unit-circle point lies strictly in the extended univalence annulus. In these disks,

    |P_n(Ψ_n(w))|=4|w|^d_n≤16/3<8.

For any c with |c|>8, every positive critical iterate has modulus ≥|c|>8, by the elementary induction in section 2. Therefore |Ψ_n|≤8 on the disks, and Cauchy's derivative estimate gives |Ψ'_n|≤32d_n on the circle. In the angular metric measured in radians, Ψ_n restricted to the circle is 32d_n-Lipschitz. Each angle lies at angular distance at most π/d_n² from a necklace sample. Its physical image differs from that sample by at most 32π/d_n. Both errors vanish.

The essential design decision is quadratic oversampling. Just d_n samples, the roots of P_n−4, would leave a nonvanishing bound from this estimate. Also, adjacent differences alone are insufficient even with oversampling: the bounded needle min(1,d x) on [0,1], on the grid j/d², has all adjacent differences at most 1/d, but its values at 0 and 1/d differ by one. This exact counterexample distinguishes a true angular modulus from a visually smooth traversal or a maximum-edge test.

Lean: bernoulli_lower, collar_power_bounds, needle_short_pair, needle_adjacent. Cauchy's estimate and the elementary circle geometry are written applications. The metric result below formalizes precisely the required vanishing input AND output interpolation.

### 4. Metric transfer and equivalence to MLC

Let S be the unit circle with its intrinsic angular metric, F_n=Ψ_n|S, and G_n the necklace angle grid. The preceding bounds imply VanishingMesh: for every t>0, at all sufficiently late n every angle x admits a grid point a with angular distance <t and |F_n(x)−F_n(a)|<t. For either relation on levels (same-level, or all pairs of levels), the grid modulus is equivalent to the full modulus. In the nontrivial direction use a grid modulus at ε/3 and δ; approximate x,y in both metrics with errors <min(δ/3,ε/3). The grid pair lies within δ by the angular triangle inequality; the physical distance is <ε by the physical triangle inequality.

If the cross-level full modulus holds, the maps are uniformly Cauchy (take equal angles), and completeness gives a uniform limit g:S→C. Using one sufficiently late map in the same-level inequality and the uniform error shows g is uniformly continuous. Conversely any uniform limit with a uniformly continuous g gives the cross-level modulus by three triangle terms. This whole argument is formalized without a compactness or complex-analysis premise in grid_iff_tail, tail_modulus_limit, uniform_limit_tail, grid_limit_iff.

We now identify these conditions with actual MLC:

(MLC ⇒ cross-level). The classical Carathéodory extension criterion for a full continuum gives a continuous extension of Ψ to the circle. The phase lock places Φ(Ψ_n(w)) uniformly near w for |w|=1, within a fixed compact exterior annulus. Uniform continuity there implies F_n→Ψ|S uniformly, giving the cross-level condition.

(Cross-level ⇒ MLC). The Lean metric result gives uniform convergence F_n→g to a continuous g. Put b_n=4^(1/d_n) and H_n(w)=Ψ_n(w)−b_n w. These are holomorphic on the exterior including infinity and continuous on its closure. By the maximum principle, for all n,m,

    sup_(|w|≥1) |H_n(w)−H_m(w)|
       ≤ sup_(|w|=1) |H_n(w)−H_m(w)|.

Since b_n→1, uniform Cauchy convergence on the circle gives uniform Cauchy convergence of H_n on the closed exterior. The limit equals Ψ(w)−w for |w|>1 by the phase lock and extends continuously across the circle. Thus Ψ extends continuously to the circle and Carathéodory yields MLC.

(Same-level ⇒ cross-level). By metric transfer the tail family F_n is equicontinuous (add finitely many initial continuous maps). It is uniformly bounded by 4 on S, using the actual orbit bound. Arzelà–Ascoli gives a uniformly convergent subsequence with continuous limit. The preceding maximum-principle argument applies verbatim to this subsequence, so MLC holds. MLC gives the cross-level condition, finishing the equivalences. No assumed boundary landing, a priori bounds, density of hyperbolicity or marked-width estimates enter.

One can express the independent remaining problem entirely as an algebraic necklace question:

    lim_(q→∞) limsup_(n→∞) max{ |a_(n,i)−a_(n,j)| :
        min(|i−j|,d_n²−|i−j|) ≤ d_n²/2^q } = 0.

The inner maximum is over a finite explicitly defined root set, with no numerical conformal map; all its distances can be compared with rational thresholds by algebraic isolation. The integer cutoffs can be floored. Using normalized angular turns instead of radians only rescales δ. For fixed q this maximum is nonnegative and ≤8. The order of the two limits matters: no finite list of levels supplies the uniform tail. Non-MLC, if true, gives a fixed positive separation and arbitrarily late levels with arbitrarily short angular index separations. Conversely a verified uniform tail modulus closes this alternative route to MLC.

## Dependencies

The ledger target is H4_RIGIDITY, specifically its objective of parameter rigidity/connected relative neighborhoods. This is an independent global replacement criterion, not an implication from the existing H1–H3 gates. No open ledger row is assumed. Actual polynomial definitions and their monic degree are imported from QuadraticCriticalTransversality.lean; the geometric weight and convergence from QuadraticEscape.lean. The complex-log bound is Mathlib Analysis/SpecialFunctions/Complex/LogBounds.lean, norm_log_one_add_half_le_self, at the repository's pinned revision 81a5d257c8e410db227a6665ed08f64fea08e997. 

Classical analytic inputs: Douady–Hubbard normalized parameter uniformization and the escape-rate formula (see M. Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol. I–II, §34.1, Theorem 34.1 and equation (34.1), p. 467, and §34.3; https://www.math.stonybrook.edu/~mlyubich/book.pdf); Riemann mapping theorem and maximum/minimum modulus and Cauchy derivative estimates; Carathéodory continuous extension theorem in the full-continuum formulation (e.g. J. Milnor, Dynamics in One Complex Variable, 3rd ed., §17, and C. McMullen, Frontiers in Complex Dynamics, discussion of Conjecture MLC and Carathéodory's theorem); Arzelà–Ascoli on a compact metric domain. The existing polynomial equipotential/Faber literature is relevant: Ewing and Schober, The area of the Mandelbrot set, Numer. Math. 61 (1992), 59–72; Bittner, Cheong, Gates and Nguyen, New approximations for the area of the Mandelbrot set, Involve 10 (2017), 553–572, §2. We do not claim the introduction of polynomial lemniscates or Faber polynomials as novel. The particular phase-locked oversampled necklace criterion and its metric negative control are the proposed contribution; no exhaustive priority search was performed.

Lean source: [AlgebraicNecklaces.lean](../../formalization/weighted/AlgebraicNecklaces.lean). Reproduce from formalization/weighted with lake build AlgebraicNecklaces, then the repository's usual axiom and source-coverage audits. The authoring environment lacks Lean and network shell access; kernel verification must be established by actual CI, not inferred from the source. The proof above is an author-side mathematical argument, not independent specialist review.

## Boundary

No assertion that either necklace modulus holds. No uniform physical-distance estimate from the phase lock alone, no unconditional external-ray landing for all angles, no status change to H4 or MLC. The actual conformal uniformization, Cauchy interpolation, maximum-principle transfer, and final Carathéodory/Arzelà–Ascoli bridges are written mathematical proofs using classical theorems, not new Lean-certified declarations about conformal maps. The Lean theorem index records model/metadata only for that reason. The exact algebraic root ordering is proved to exist, not implemented as an isolation algorithm. This packet is a proposed alternate interface, not an all-scale KKL theorem and not a priority claim. A full kernel formalization of those classical bridges and a proven all-level necklace modulus remain separate tasks.

## Attribution

AI-generated research contribution under the user's request for an independent route. Uses the archive's actual orbit polynomial and geometric clock, classical exterior theory, and pinned Mathlib. No human mathematical review. Released under the repository's CC0 license.


## Independent exact arithmetic regressions

Run `python contributions/algebraic_necklaces_20261210/check_algebraic_necklaces.py` from the repository root. The script exited 0 in contribution-intake CI (run 48710728116, job 149733060196). It checks squarefreeness at six levels, exact rational complex growth and phase-product regressions, collar powers and adjacent-edge negative controls. These are finite checks, not a proof of the infinite oscillation bound or a substitute for Lean compilation.


## Follow-up: vanishing collar action

[COLLAR_ACTION.md](COLLAR_ACTION.md) proves a stronger written theorem: linear-size root sets of P_n−4 suffice; the sum of squared diameters of the elementary arcs tends to zero, bounded by 16π times a vanishing physical semialgebraic collar area. It also excludes all windows on a growing computable mesoscopic scale. [NecklaceCollarAction.lean](../../formalization/weighted/NecklaceCollarAction.lean) formalizes the actual area limit and discrete transfer. The area-to-action conformal comparison remains a written analytic proof. The earlier weighted CI failed on elaboration diagnostics, and those have been repaired in the branch; the new head requires its own complete build and axiom audit. No H4 or MLC status changes.

The tighter collars are pairwise disjoint at different iteration levels, giving a finite total quadratic action budget and the reciprocal-width obstruction in Sections 7–8 of COLLAR_ACTION.md. An exact rational area oracle is included and was executed locally. The complex Jacobian comparison now has a Lean proof source; other classical analytic bridge steps remain written. See the actual build results on the PR.


## Follow-up: actual algebraic genealogy

[GENEALOGY.md](GENEALOGY.md) develops the actual parent–child phase lock at target 16, a finite three-visit physical energy bank, exact reciprocal critical-polynomial secants, and the finite binary descendant entropy barrier. [NecklaceGenealogy.lean](../../formalization/weighted/NecklaceGenealogy.lean) gives explicit proof sources for the algebraic and finite counting/flow theorems. The written global replacement criterion is uniform cancellation of the signed secant sums; no such cancellation is claimed. This is a further partial result, not H4 or MLC closure.


## Follow-up: incompatible arithmetic and geometric clocks

[ARITHMETIC_CLOCK.md](ARITHMETIC_CLOCK.md) derives the exact consecutive-level resultant valuation at every target 2^s (s≥2) and the characteristic-two Frobenius obstruction to rational angular parenthood. [NecklaceArithmeticClock.lean](../../formalization/weighted/NecklaceArithmeticClock.lean) gives Lean proof sources for the Sylvester resultant valuation and actual residue-root obstruction; the unramified Galois lift is a written classical argument. No MLC status change.

The all-pairs extension (ARITHMETIC_CLOCK.md §5) derives exact valuations controlled by gcd and primitive residue return periods, with 168 exact resultant regressions and 3840 modular checks. NecklaceLocalClock.lean formalizes the actual ultrametric block law and exact local return clock. The unramified lifting and final divisor census remain written analysis. No H4/MLC closure.


## Phase-field and conjugate-energy bridge

[PHASE_FIELD.md](PHASE_FIELD.md) derives the sharp residue-model two-fiber divisibility obstruction, quadratic local coefficient-field lower bounds and lcm growth across scales. It also proves a complementary logarithmic energy budget for arithmetic conjugates of actual algebraic matching differences: small Archimedean mean energy is exceptional among embeddings. [NecklacePhaseField.lean](../../formalization/weighted/NecklacePhaseField.lean) formalizes the finite residue clock and actual field-norm inequalities; the unramified lifting and phase-sensitive identification are written. No uniform signed secant cancellation or MLC closure is claimed.


## Positive phase-sensitive calibration

[ALIGNMENT.md](ALIGNMENT.md) derives the exact first positive/negative Laurent coefficients at every finite radius-16 level, uses them to recover cyclic orientation and start from the discrete first harmonic, and proves a quantitative angular calibration for energy-minimizing cyclic shifts, a fixed reversed-orientation energy obstruction, and a written critical Sobolev/mean-square convergence result. [NecklacePhaseAlignment.lean](../../formalization/weighted/NecklacePhaseAlignment.lean) gives the explicit finite Fourier/energy inequalities and two-jet implication. Numerical continuation is labeled evidence only. These results retain phase information rather than treating Galois conjugates as interchangeable. No MLC closure.


The split deformation has an exact all-pairs Sylvester resultant at arbitrary integer coupling times, and a sharp derivative-product valuation change between the uncoupled and odd-coupling endpoints. See ALIGNMENT.md §8, NecklaceSplitResultant.lean and check_split_homotopy.py. These are new actual-polynomial statements; their finite test suite was executed locally. The derivative-product interpretation uses the written simple-root continuation, and the new Lean source requires successful CI.
