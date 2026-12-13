---
ledger: MLC
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="persistent-parameter-joins-20261210"></a>

# Two-clock persistent parameter joins: an exact finite-test reformulation of MLC

Ledger statement: the Mandelbrot set is locally connected.

## Claim

For the actual bounded critical-orbit locus M of z ↦ z²+c, define p₀(c)=0, pₖ₊₁(c)=pₖ(c)²+c, and

    Aₙ = { c : |c| ≤ 4, |pₖ(c)| ≤ 5 for every 1 ≤ k ≤ n }.

For r,δ>0 and integers m≥n let J(r,δ;n,m) mean: for **every** x,y∈Aₘ with |x−y|<δ, y lies in the connected component of x in Aₙ∩closedDisk(x,r). Then

    M is locally connected
    iff ∀ k∈ℕ ∃ j∈ℕ ∀ n∈ℕ ∃ m≥n : J(2⁻ᵏ,2⁻ʲ;n,m).

The finite-parameter tests are semialgebraic component problems. No assertion is made that the alternating infinite condition holds. Neither marked widths nor a canonical quotient nor any existing candidate gate is used as a premise.

## Evidence

### 1. Why the clocks are independent

The carrier clock n fixes where a connection is permitted. The endpoint clock m determines which apparent points have survived. The endpoint threshold δ must be chosen once for the requested radius r, before n is known; m may then depend on n. Swapping these quantifiers is not licensed.

For any nested compact exhaustion Aₙ with intersection K in a metric space, any closed F and x∈K∩F,

    component(K∩F,x) = ⋂ₙ component(Aₙ∩F,x).

Each component on the right is compact (closed in a compact subspace), preconnected, contains x, and the components are nested. Their intersection is preconnected by the archive's directed compact intersection theorem. It lies in K∩F, so maximality gives inclusion in the left side. The converse follows from monotonicity of components. This is a limit of full geometric components, not a limit of arbitrary chosen paths.

If J holds in the displayed quantifier order, take x,y∈K within δ. They belong to Aₘ for every m. The component identity with F=closedDisk(x,r) implies that y is in the same component of K∩F as x. Thus for every r>0 there is one δ>0 such that each component of K∩closedDisk(x,r) containing x contains K∩openDisk(x,δ). Taking r smaller than a prescribed neighborhood radius gives a connected **relative neighborhood** basis. This proves local connectivity, including at non-path-connected candidate limits.

### 2. The converse, and the interior cushion

Let K be compact and locally connected. For any r>0 there is d>0 so that points a,b∈K within d lie in one connected subset of K∩closedDisk(a,r/2). Indeed cover K by connected relatively open subsets each contained in a ball of radius r/6 around its chosen center (or radius r/3 when proving the uniform join statement with radius r). A Lebesgue number of this cover supplies d.

Suppose additionally K⊂int Aₙ for each n. Fix n. By compactness, some e>0 has its open e-neighborhood of K contained in int Aₙ. Also nested compact exhaustion implies that for every t>0, eventually Aₘ is inside the open t-neighborhood of K (otherwise a cluster point outside that neighborhood would belong to every Aₙ). Put δ=min(d/3,r/6) and t=min(e/2,d/6,r/12), and choose m≥n with Aₘ inside this t-neighborhood.

For x,y∈Aₘ with |x−y|<δ, choose a,b∈K with |x−a|,|y−b|<t. Then |a−b|<2t+δ≤2d/3<d. The core component C in K∩closedDisk(a,r/2) joins a,b. The closed balls of radius t around a and b are contained in Aₙ, and contain x,y respectively. Their union with C is connected. Every point of this union is within r of x: the three bounds are 2t, r/2+t and 2t+δ. Hence J(r,δ;n,m). The endpoint scale δ does not depend on the carrier clock.

The actual Aₙ are compact and nested. The elementary escape estimate already formalized in QuadraticEscape gives, for a bounded critical orbit, |pₖ(c)|≤1+|c|. Since |c|²≤|c²+c|+|c|≤1+2|c|, we get |c|≤3 and |pₖ(c)|≤4. Thus M⊂int Aₙ for every finite n. Conversely, a parameter in every Aₙ has orbit bounded by 5, so belongs to M. All padding and the actual identification are explicit.

Restricting r,δ to dyadic radii changes nothing: powers of 1/2 are cofinal at zero, and the test is monotone under increasing r, decreasing δ, decreasing n, or increasing m. The Lean theorem actual_mlc_iff_dyadic states the exact equivalence.

### 3. An adversarial example: the one-clock replacement is false

Set tₙ=2⁻ⁿ and Gₙ=[−tₙ/2,tₙ/2]∪{tₙ} in the real line. These are nested compact semialgebraic sets; Gₙ₊₁⊆[−tₙ/2,tₙ/2]. Their intersection is {0}, and {0} is in every interior. For every δ>0 some n satisfies tₙ<δ, yet 0 and tₙ belong to different components of Gₙ, even without clipping by a ball. The two open half-lines cut at 3tₙ/4 separate them. Therefore demanding m=n for all n fails at every positive radius despite a locally connected limit. The formal theorems ghostStage_antitone, ghostStage_limit and ghost_one_clock_fails encode the obstruction for all δ, not just a numerical example.

### 4. The finite algebraic decision interface

Write pₖ=uₖ+ivₖ, c=a+ib. The integer polynomials obey

    u₀=v₀=0,
    uₖ₊₁=uₖ²−vₖ²+a,  vₖ₊₁=2uₖvₖ+b.

Aₙ has rational polynomial inequalities a²+b²≤16 and uₖ²+vₖ²≤25. The clipped family has the additional inequality (a−x_re)²+(b−x_im)²≤r². For rational r,δ and fixed n,m, the graph of the relation "u and v in the same connected component of the fiber over x" is effectively semialgebraic: apply effective semialgebraic trivialization to the projection of the clipped family onto x. On each trivialization stratum, the relation is the finite union of the products of each fiber component with itself; pull back by the trivialization. Intersect with u=x, with both endpoints in Aₘ, and with squared endpoint distance <δ². Real closed field quantifier elimination decides whether a bad pair exists. A finite question therefore admits exact algebraic certification in principle, with no ray-landing or floating-point oracle. This is a written application of external real algebraic geometry, **not** a Lean-implemented CAD/quantifier-elimination engine or a complexity guarantee.

For a cheap exact first test, A₀=A₁=closedDisk(0,4), so convexity shows J(r,δ;0,m) and J(r,δ;1,m) for m≥n and δ≤r. The first interesting carrier stage is n=2. The accompanying Python regression uses exact rational orbit arithmetic and checks the ghost separation and monotone schedules; it does not decide the general semialgebraic predicate.

### 5. Lean evidence

`formalization/weighted/PersistentParameterJoins.lean` contains the full generic compact-component equality, the local connectivity implication and converse, the actual polynomial-sublevel exhaustion and dyadic quantifier theorem, and the one-clock counterexample. Run:

    cd formalization/weighted
    lake build PersistentParameterJoins

The pinned compiler is not available in the authoring environment; the three initial modules passed the repository's weighted build and transitive audit at d01795fff9997677caea28320c0681f95d279939 (run 48604829187). Later modules and the final PR head require their own verification. The classical semialgebraic decision procedure and its effective implementation are outside this Lean module.

## Dependencies

No new ledger premise is assumed. Imports from the repository: QuadraticEscape (orbit_continuous, escape_zero_iff_bounded, escape_zero_orbit_bound) and LeastSaturatedCarrier (directed_carrier_preconnected). The elementary coarse norm estimate is reproduced from QuadraticTwinMLC, independently of its semiconjugacy results. Mathlib supplies the compactness, Lebesgue number, convexity, and locally connected space interfaces.

The effective semialgebraic decision observation uses R. M. Hardt, *Semi-algebraic local-triviality in semi-algebraic mappings*, American Journal of Mathematics 102 (1980), 291–302, and S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed. (2006), sections 5.1, 5.2 and 5.8 (CAD, components, Hardt triviality) and its quantifier elimination algorithms. See also Basu, *On the number of homotopy types of fibres of a definable map*, Theorem 1.1, https://arxiv.org/abs/math/0605517. These are classical inputs, not claims of novelty.

## Boundary

MLC remains open. No finite collection of successful tests establishes the alternating all-scale statement. No single unsuccessful test with finite m refutes MLC: it may disappear at later endpoint clocks. A refutation at some radius would require, for every proposed endpoint threshold, a carrier clock with failure for every deeper endpoint clock. No such witness is supplied. Conversely, the semialgebraic algorithm can be extremely expensive; no efficient solver or all-scale uniform endpoint modulus is supplied. The project-specific synthesis is the padded quadratic exhaustion with the ordered two-clock predicate, not a claim of priority for the classical topology or Hardt triviality. The code has not been kernel-checked locally. No ledger or gate status change is requested.

## Attribution

OpenAI ChatGPT GPT-6.2, independently developed as an alternative parameter-plane research route for the archive. Classical metric compactness, local connectivity and semialgebraic geometry are credited above. The archive's prior escape estimate and directed compact carrier lemma are reused with attribution. CC0.

### Additional adversarial and finite checks

The Lean source also explicitly encodes the ghost exhaustion's interior padding and proves that choosing the survival clock `m = n + 1` suffices for every radius on that exhaustion. The initial quadratic carrier stages coincide, and `stage_zero_test` supplies all finite tests at carrier stage zero whenever the endpoint threshold is no larger than the radius. `orbit_coordinates` records the actual integer-coefficient real/imaginary recurrence. These are proof source until the pinned Lean build confirms elaboration.

## Follow-up: finite disk graphs

`formalization/weighted/PersistentDiskGraph.lean` gives a generic finite overlap-graph reduction. It proves that a connected subset of a finite compact cover cannot cross a separation of its overlap graph; conversely, overlapping connected cells realize actual continuum connections. Given finite disk unions P_n satisfying M ⊆ int P_n ⊆ P_n ⊆ A_n, with mesh tending to zero, the new GridPersistent predicate is equivalent to local connectivity of M. Its cofinal carrier clock and independent endpoint clock retain the quantifier order. Every pair of sufficiently close fine centers must have all touching carrier disks connected in a graph restricted by the distance from the first fine center. In the forward direction choose actual endpoint-containing disks and pass to the compact component limit with radius slack. In the reverse direction first find an entire padded A_l inside P_n, choose a deeper A_s using the two-clock criterion, and use the actual connector and its two endpoint disks to force a local finite graph chain. The disk-union hypotheses must be established for the particular grid; the generic theorem alone does not supply an all-scale certificate.


## Follow-up II: an explicit rational lattice, and a universal false-positive trap

Set L_n = 16^(n+1) and h_n = 2/L_n. Enumerate integer pairs (i,j) in [-5L_n,5L_n]^2, with complex center q=(i+j sqrt(-1))/L_n. Accept q exactly when |q| <= 7/2 and |p_k(q)| <= 9/2 for every k <= n. Let P_n be the union of the closed radius-h_n disks about accepted centers.

**Geometric proof of the sandwich.** If the reference orbit is bounded by 5 through n and |d-c| <= 2h_n, the difference at step k <= n is bounded by E_k=16^k(2h_n) <= 1/4. Indeed E_0 bounds the zero initial difference, and the perturbed orbit is then bounded by 6. Factoring the difference of squares gives the recurrence bound 11E_k+2h_n <= 16E_k. The accepted-center margins imply P_n subset A_n. Conversely every parameter in M has norm at most 3 and its critical orbit has norm at most 4. Every point z at distance less than h_n from such a parameter has norm less than 4 and a lattice center q at distance at most h_n: floor both coordinates after scaling by L_n, use coordinate error <=1/L_n and the complex norm bound by the sum of coordinate absolute values. The center q is within 2h_n of the parameter; the perturbation estimate puts q inside the acceptance thresholds. Thus B(c,h_n) subset P_n, proving M subset int P_n. The mesh tends to zero. These are the hypotheses of the generic graph equivalence, discharged in the new module RationalParameterGrid.

Two closed disks with centers a,b and nonnegative radii r,s overlap iff |a-b| <= r+s. The reverse follows by the point a + (r/(r+s))(b-a) when r+s>0; coincident zero-radius disks are handled separately. Squaring the Euclidean inequality gives an exact rational test, including tangencies.

**Arithmetic recurrence.** For q=(i+j sqrt(-1))/L, write p_1(q)=(u+v sqrt(-1))/D with u=i,v=j,D=L. If p_k has this representation, update simultaneously to
    D' = D^2,
    u' = u^2-v^2+i(D'/L),
    v' = 2uv+j(D'/L).
The denominator D' is divisible by L at every step. The acceptance tests are 4(i^2+j^2)<=49L^2 and 4(u^2+v^2)<=81D^2. At equal carrier scale graph edges are integer offsets (dx,dy) with dx^2+dy^2<=16. For an endpoint index (i,j) at scale M and a carrier index (u,v) at scale L, overlap is exactly
    (uM-iL)^2+(vM-jL)^2 <= 4(M+L)^2.
All window and proximity tests likewise use squared rational distances. Rational radii and thresholds suffice in the all-scale condition by monotonicity and cofinality of dyadic numbers. The finite tests have a terminating, elementary integer implementation, without a CAD or ray-landing oracle. Runtime grows very quickly; no practical all-scale solver is claimed. The Python is independent executable regression evidence, not formally verified executable extraction from Lean.

**Universal false-positive theorem.** For any finite equal-radius disk family with radius h, the diagonal graph test with carrier and endpoint families equal automatically passes whenever 0<delta<=2h and r>=2h+delta. For close endpoint centers a,b and touching carrier centers u,v, all four centers are inside the selected window; the three-edge path u--a--b--v is guaranteed by disk overlap. Consequently every shrinking mesh family passes at a shrinking tolerance delta_n=h_n for any fixed positive window radius once the mesh is small enough. The result makes no assumption about the topology of its limit. An experiment that lets proximity shrink with resolution can therefore certify essentially nothing about MLC, even if all its graph tests pass. This does not rule out a uniform positive threshold at each requested macroscopic radius.

Run the independent exact regression and optional full finite test:
    python contributions/persistent_parameter_joins_20261210/check_rational_disk_graph.py
    python contributions/persistent_parameter_joins_20261210/check_rational_disk_graph.py --test 0 0 7 1/2

Build the new modules:
    cd formalization/weighted
    lake build PersistentParameterJoins PersistentDiskGraph RationalParameterGrid

The first module's corrected weighted compilation passed; the new modules are submitted proof source pending the pinned compiler and trust audit. MLC and the uniform all-scale graph condition remain open. No ledger promotion or claim that these classical ingredients are globally new is requested.


## Follow-up III: the margin-stable persistence defect spectrum

The repaired three-module reduction (commit d01795fff9997677caea28320c0681f95d279939) passed the weighted Lean kernel build and transitive axiom audit (run 48604829187), as well as the archive's model-to-geometry and research validation workflows. The following new module is submitted separately for compilation.

At fixed n,m,r let B(n,m,r) be the finite set of squared distances |a-b|² over endpoint center pairs with at least one failed carrier contact demand. If B is empty, every tolerance passes. Otherwise let d²(n,m,r)=min B. Since proximity is strict, GridTest at nonnegative delta holds **iff delta² <= d²(n,m,r)**, including equality. A minimum is attained by an actual failed contact pair; this is an exact threshold, not a statistic. If delta+h_n+h_m<=r, both touching carrier centers lie inside the local window by the triangle inequality, so a failed demand admits a genuine finite graph cut certificate: one subset contains the source, omits the target and has no overlap edge to its complement. Without that slack a failed demand may be mere geometric clipping.

Define GoodAt(K,R,D) to mean that all true pairs closer than D join inside the closed radius-R ball centered at the first point. Two sharpened clock statements hold for any finite disk system satisfying the earlier sandwich and shrinking mesh:

* If GoodAt(K,R,D) and R<r, delta<D, then eventually in n, for each n all sufficiently deep m pass GridTest at (r,delta). Proof: choose a small tube about K inside P_n, then use compact exhaustion to bring every endpoint center into that tube. Attach its complete disk to a genuine small continuum in K using convex balls. The union has radius at most R+3t about the first endpoint center and every carrier disk meeting it has its center within R+3t+h_n. Choose t and the meshes inside the strict slack; the finite-cover cut lemma forces every contact pair into one component.
* If GoodAt(K,R,D) fails, R>0, r<R, D<delta, then for **all sufficiently late n and every m>=n**, GridTest at (r,delta) fails. Otherwise cofinal pairs of clocks pass. Pick true endpoint-containing disks at each passing pair; the added distance and radius errors go to zero, and the compact component intersection identity forces actual joins at (R,D), a contradiction.

Thus failure is not just a subsequence phenomenon and success can be made eventual in the survival clock. At any continuity radius of the monotone capped physical tolerance profile, these two margin inequalities squeeze the corresponding iterated lower and upper finite defect envelopes to the physical tolerance (with strict thresholds handled by approaching from either side). This last numerical-profile description is an interpretation of the proved predicate inequalities; no separate formalization of real limsup/liminf or convergence rate is asserted. The all-scale positivity of the physical tolerance remains precisely the unresolved question.

Lean source: PersistenceDefects.lean; core declarations eventual_grid_of_goodAt, goodAt_of_cofinal_grid, physical_failure_forces_tail, actual_eventual_success, actual_tail_failure, gridTest_iff_min_defect, min_defect_has_witness and bad_contact_cut. No new ledger promotion.


## Follow-up IV: a genuine quadratic ceiling from the period-two root

This is an obstruction to an excessively strong positive modulus, not to local connectivity itself. At the actual period-two root a=-3/4, use the classical characteristic parameter rays of angles 1/3 and 2/3, which land together at a. Their union with a and infinity is a Jordan curve; its open complementary sides contain the main cardioid and period-two component respectively, and cover M except a. Classical inputs: D. Schleicher, "Rational parameter rays of the Mandelbrot set," Astérisque 261 (2000), Proposition 3.1 and Theorem 1.1; J. Milnor, "Periodic orbits, external rays and the Mandelbrot set: an expository account," Astérisque 261 (2000), 277–333, [primary source](https://www.numdam.org/item/AST_2000__261__277_0.pdf), Theorem 1.2 (p. 280: wake and separation), explicit periods 1 and 2 (p. 307: the fixed-point multiplier image, period-two multiplier 4(c+1), root -3/4 and portrait {{1/3,2/3}}), Lemma 6.1 (p. 308: the two adjacent hyperbolic components lie on opposite sides), and Theorem 6.5 (pp. 310–312: multiplier uniformization). For the cover clause, the rays except their landing point lie in the exterior of M; hence the two open complementary sides cover M minus the root. The two attracting-component formulas identify the open multiplier-disk images with the period-one and period-two components named in Lemma 6.1. Membership of an attracting component in M is the classical critical-basin input used in Milnor’s definition and discussion of hyperbolic components in §6. These classical parameter-plane inputs are **explicit hypotheses RootCutData** in Lean, not formalized ray landing theorems.

For 0<e<=1/8 let alpha=1/2+e, beta=2+e, and 0<t with t²<=e/32. Take the two parameters
    a_t = -3/4+(alpha+1/4)t²-alpha² t⁴/4 + i(t-alpha t³/2)
    b_t = -3/4-beta t² + i(t-alpha t³/2).
The multiplier lambda=-1+alpha t²+it has squared norm 1-2e t²+alpha² t⁴<1 and a_t is its cardioid image. The squared norm of b_t+1 is 1/16-e t²/2+(beta²-alpha)t⁴+alpha² t⁶/4<1/16. Both points are strictly inside their respective actual components. Their horizontal gap is <=(11/4+2e)t²; the height gives distance from the root >=(1-e/64)t. Any connected subset of M containing both must contain the root, by the two open sides of the ray separation. In particular no connected subset in a ball about a_t that misses the root can join the two points.

For every C>11/4 choose e=min(1/8,(C-11/4)/16) and take t=(1+e)r, for 0<r<=e/16. Then the root distance is strictly greater than r and the horizontal gap is strictly less than C r². Thus GoodAt(M,r,C r²) fails for all such r. Equivalently, the supremal permissible endpoint tolerance has limsup after division by r² at most 11/4. This is a one-sided upper ceiling: the sharp constant for the global MLC modulus could be smaller, and there is no positive lower bound here. A uniform Lipschitz or Hölder join-radius bound with exponent greater than 1/2 is impossible under the same classical root separation; this follows from the two points whose distance is O(t²) while their necessary join radius is Omega(t). The sharp asymptotic bound and its tail transfer are encoded in BasilicaDefect.lean, theorem asymptotic_quadratic_ceiling and basilica_forces_graph_tail. The exponent reformulation is written, not a separate Lean real-power theorem. No local-connectivity conjecture is assumed in the root separation.

In particular this is a calibration target for the exact defect spectrum: any proposed positive all-scale law must respect the quadratic upper ceiling already at the period-two satellite. The new module's compiler and trust status must be checked at its own revision.


## Follow-up V: independent finite escape-wall certificate

This is a separate unconditional finite mathematical witness (not an all-scale theorem). It uses neither the ray split nor Fatou's theorem. Take a=-47/64+i/8 and b=-101/128+i/8, with |a-b|=7/128<1/16. Both belong to the actual bounded critical-orbit locus. The proof is via explicit trapping disks: the critical orbit for a enters a radius-1/512 disk at step 1312, invariant under one iterate; the critical orbit for b enters a radius-1/256 disk at step 366, invariant under two iterates. Their dyadic centers and exact rational norm and residual bounds are recorded in the Lean and Python files. The trapping inequality is derived by factoring differences of squares; the positive-return bounded subsequence forces zero actual escape using QuadraticTrappingEscape.

Every point of the continuous vertical segment W={-3/4+iy:1/16<=y<=3/16} has an actual critical iterate of norm >5 at some k<=54. This is not a grid of tested sample points: subdivide the input segment adaptively, enclosing **all** complex parameters in each subsegment by one closed parameter disk. Use fixed scale S=2^64 and integer approximate orbit center (u,v) with outward error e/S. Let N=floor(sqrt(u²+v²))+1. For parameter disk radius eps/S the rounded next center is
    u' = floor((u²-v²)/S)+a,
    v' = floor(2uv/S)+b,
    e' = floor((2N+e)e/S)+eps+3.
The bound follows from |z²-w²|<=|z-w|*(2|w|+|z-w|), two coordinate rounding errors each at most 1/S, and outward integer division. The lower escape certificate is floor(sqrt(u²+v²)) > 5S+e. It checks the actual norm for every orbit in the input parameter disk.

The independently executed byte-identical Python certificate (blob 98e348cabec3cd7428f136230c6b3d6580ce57af) covers W with **2746** contiguous closed rational subintervals, maximum bisection depth 15, maximum escape step 53, and strictly positive minimum certified escape margin 47114000436527125/9223372036854775808. The trapping disk entry and return inequalities both passed exact rational arithmetic. This supplies W disjoint from A_54 and both endpoints in every A_m. Any connected set in A_54 intersected with the closed disk of radius 1/16 about a and containing a,b would cross the line Re z=-3/4 at a height in W, impossible. Thus J(1/16,delta;54,m) fails for every m whenever delta>7/128. This is a nontrivial local obstruction (endpoint separation is strictly less than the allowed joining radius), not a failure caused just by the endpoint lying outside the ball. It also gives a finite actual upper bound on the physical tolerance at radius 1/16. Nothing in this finite result refutes MLC.

Lean source: DyadicOrbitBalls.lean (outward arithmetic and universal orbit semantics), BasilicaFiniteBarrier.lean (adaptive wall soundness, finite certificate and trapping, actual parameter obstruction). The certificate uses proof-producing Lean call-by-value reduction (`cbv`/`decide_cbv`), not a trusted native-code decision procedure. To bound individual normalization work the wall is split into 64 initial closed bands, each certified independently and recombined using `wallCheck_combine`. The arithmetic recurrence and geometric interval endpoints are unchanged. The latest pinned build must confirm elaboration, runtime feasibility and the axiom audit. The Python certificate is an independent exact check of the arithmetic, not a claim that Lean compilation has already succeeded.

Run: python contributions/persistent_parameter_joins_20261210/check_basilica_barrier.py

### Explicit all-later graph obstruction

The finite wall yields, for every `54 ≤ n ≤ m`, failure of `GridTest rationalGrid (15/256) (29/512) n m`, despite `29/512 + mesh n + mesh m ≤ 15/256`. Hence there is a genuine graph cut, not merely an endpoint outside the window, and a squared bad-distance witness below `(29/512)^2`. The proof uses the wall at carrier 54, the rational-grid covering property, triangle inequalities and monotonicity; it does not enumerate those late graphs. This is a fixed-radius upper bound and does not settle all-scale positivity. The latest theorem source remains subject to Lean CI verification.

## Referee scope clarification (2026-12-10)

The finite graph predicate quantifies over all pairs of touching carrier disks. If an endpoint disk has no touching carrier disk, its associated demands are vacuous; this is intentional, not a proof that arbitrary finite-stage endpoints lie in the carrier. In the forward limit argument the true points are in every P_n, so they always supply contacts. In the reverse direction sufficiently late endpoint disks attach inside the fixed carrier, using the strict margins and compactness. No monotonicity of the disk unions P_n is assumed. The code-level `GridTest` uses noncomputable finite real/complex data; the integer Python checker is a separate reference implementation, not a formally verified extraction. The finite semialgebraic decision observation is not needed by the Lean graph reduction. No effective Hausdorff convergence rate, decidability of MLC, positive all-scale modulus, global sharpness of 11/4, or exhaustive originality review is claimed.

### Formal scalar tolerance (referee revision)

The Lean definition cappedTolerance takes the real supremum of admissible tolerances in [0,1]. The supporting lemmas establish monotonicity of the GoodAt predicate, nonemptiness and boundedness of the supremum candidates, the upper bound from a failed tolerance, and positivity if and only if some positive tolerance succeeds. The theorem actual_mlc_iff_positive_tolerance restates the all-scale equivalence for this scalar without asserting that the positivity condition holds. Theorems capped_tolerance_quadratic_ceiling and actual_capped_tolerance_bound express the conditional basilica ceiling and the independently certified finite bound using the same definition. These additions require the current weighted compilation and transitive axiom audit.

The independent deterministic rational geometry oracle in check_referee_graph.py checks the reference graph algorithm, including strict distance thresholds, closed tangencies, clipped contacts, missing contacts and two lattice scales. In the reproduced 508-case suite, 320 cases pass and 188 fail; every returned failure witness is checked against the independent oracle. This is a regression test, not a verified extraction or an exhaustive graph theorem.

See REFEREE.md for the claim-level review and the merge gate.
