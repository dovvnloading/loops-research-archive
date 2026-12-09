---
ledger: DIRECT_DECORATION_END_PRIME_END_COFINALITY
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="compact-prime-end-correspondence-20261209"></a>

# Compact angular–physical impression correspondence and contact

## Claim

For nested compact metric angular footprints A_n, positive nonincreasing heights H_n tending to zero, and an exterior coordinate map ψ with compact initial physical trace closure, the localized impression relation is compact and has exact angular and physical projections onto the surviving footprint and the nested physical cluster set. If that cluster set is preconnected, every cover of the surviving footprint by two nonempty compact subsets has an impression contact across the cover. Consequently, at every positive angular tolerance, any two surviving angles are joined by a finite chain whose steps are either genuine physical impression contacts or angular distances below that tolerance. No finite rank, point landing, or continuity of ψ at height zero is required.

## Evidence

Write T_n = {(a,h): a ∈ A_n, 0 < h ≤ H_n}, E = ⋂_n closure(ψ(T_n)), L = ⋂_n A_n, and I(a) for the localized impression in PrimeEndImpressionDecomposition. Keep the angular label in the limit:
G = ⋂_n closure({(a,ψ(a,h)) : (a,h) ∈ T_n}).

1. G is closed. Its fiber at a is exactly I(a). If (a,z) belongs to G, choose a depth k ≥ n with H_k < ε, and approximate (a,z) at that depth to within min(ε,δ) in the product metric. This gives a point of T_n in the angular-height ε-wedge about a whose physical image is within δ of z. Conversely, the localized-impression condition supplies such simultaneous approximations at each fixed n, for arbitrary tolerance. The joint closure identity does not require angular compactness or a boundary extension of ψ.
2. G is contained in L × E, since every approximating pair at stage n belongs to A_n × closure(ψ(T_n)), a closed product. Hence G is a closed subset of the compact initial product. Conversely every a ∈ L has a nonempty localized impression by the prior restricted_impression_nonempty theorem, and every z ∈ E belongs to at least one localized impression by exterior_impression_decomposition. Thus both coordinate projections are exact.
3. For any compact P ⊆ X, the union of I(a) over a ∈ P is compact: it is the second projection of the closed subset G ∩ (P × closure(ψ(T_0))) of a compact product. This is the new compact-union mechanism; it does not use a finite union or continuity of the boundary map. In particular, for a compact cover P,Q of L, the two unions of impressions are closed, nonempty, contained in E and cover E. Preconnectedness forces them to intersect, giving an exact contact between angles from P and Q.
4. For ε > 0, define an edge between surviving angles whenever their distance is < ε or their localized impressions intersect. The set of angles reachable from a fixed surviving angle by finitely many edges and its complement in L are both closed: any limiting angle in L of one side is within ε of a member of that side and therefore belongs to the same side. Both are compact. If an angle is not reachable, the two nonempty compact sides give a contact by step 3, extending the path, a contradiction.
5. This does not imply exact finite contact chains at infinite angular rank: the abstract trace A_n=[0,1], H_n=1/(n+1), ψ(a,h)=a has E=L=[0,1], I(a)={a}, and no contact between distinct angles, although every positive-tolerance chain exists. This example is an abstract coordinate example, not a quadratic Julia-set counterexample.

Lean candidate: formalization/weighted/CompactPrimeEndCorrespondence.lean. The written argument above is independent of compilation; candidate declarations require exact-head CI and the axiom audit. The current chat environment has no Lean executable and cannot clone the repository by network git. No successful kernel check claimed.

### Second pass: signed Böttcher transport and endpoint completion

The native November 26 proof (§4) transports the two signs along the dividing-ray portrait. We now generalize the mechanism to the angular doubling **grand orbit** and formalize the coordinate transport rather than assume cofinality of image wedges.

Use a real angular lift ψ: R × R → C, with continuity on positive height, compact initial wedge closures, period one in the angular coordinate, and the actual equation f_c(ψ(x,h)) = ψ(2x,2h) for h>0. Values at nonpositive height are unused. The two signed wedges are (θ−ε,θ] × (0,ε) and [θ,θ+ε) × (0,ε), both including the radial line. The signed impression I_s(θ) is the intersection of physical closures over all ε>0.

1. The full impression is exactly I_−(θ) ∪ I_+(θ): at each radius the two sides cover the full wedge, and if a point fails both limiting membership tests, the smaller of the two failed radii excludes it from the full impression. The sides are connected nonempty compact limits: positive-height continuity carries the connected rectangles to connected physical sets, then nested compactness applies.
2. The closures of the radial traces at positive heights form a nonempty nested compact family in the initial physical closure. Their intersection gives a common radial cluster point in both sides, without assuming ray landing.
3. For d>0, the affine map (x,h) ↦ (dx+t,dh) takes each signed wedge bijectively to the same sign about dθ+t at radius dε. The inverse is ((x−t)/d,h/d). For the actual quadratic equation, derive d=2^n and arbitrary integer t from the one-step equation and period one. Then f_c^n maps each physical wedge **onto** the corresponding rescaled physical wedge. Compact source closures and continuity give exact image covariance through the nested intersections:
   f_c^n(I_s(θ)) = I_s(2^n θ+k), k integral.
4. A side is a singleton iff its image side is: one direction is immediate, the other follows because the connected side lies in a finite fiber of the actual polynomial iterate. Hence singletonness, separately for each sign, is invariant under grand-orbit equivalence (there exist m,n≥0 and integer k with 2^mθ=2^nη+k).
5. The two signs can be seeded at different grand-orbit angles with different clocks and without matching the physical seed values. The common radial cluster identifies the two singleton values at θ. In particular, if one side of an endpoint is retained at every depth of a singleton physical trace, it supplies a seed automatically; only one opposite-side seed anywhere in the same grand orbit is needed. The full impression then equals that physical end. Singletonness of both sides also gives uniform shrinking of all positive-height wedges to that point, by compactness, not just radial convergence.

New module: `formalization/weighted/PrimeEndSignedTransport.lean`. Its principal declarations are `quadratic_side_impression_covariance`, `side_singleton_grand_orbit_iff`, `full_impression_of_grand_orbit_seeds`, `endpoint_full_eq_singleton_trace_of_other_seed`, and `singleton_sides_shrink_full_wedge`.

### Sharp inverse-diameter theorem

For any preconnected S⊆C, any c∈C, n≥0, x,y∈S, there exist a,b∈S such that

  (|x−y|/4)^(2^n) ≤ |f_c^n(a)−f_c^n(b)|/4.

Proof at n=1: connectedness gives z∈S with |z−x|=|z−y| (the difference of distances is continuous and has opposite signs at x,y). Their common distance is at least |x−y|/2. By the triangle inequality |z+x|+|z+y|≥|x−y|, so one sum norm is at least |x−y|/2. The exact factorization f_c(z)−f_c(w)=(z−w)(z+w) for w=x or y yields the desired pair and the normalized square inequality. At n+1, use the witness at n, square the nonnegative normalized inequality, then use the one-step witness on the connected image f_c^n(S), lifting its two points back into S. This requires neither path connectivity nor univalence.

Taking the supremum of source distances gives diam(S) ≤ 4 (diam(f_c^n(S))/4)^(1/2^n) for nonempty S with finite image diameter. The power form avoids fractional-power library assumptions. The normalization is sharp: c=−2 and S=[−2,2] have diameter 4 and f_c(S)=S. No global originality claim; this is a direct elementary proof for actual quadratic carriers. The Lean example proves forward invariance and endpoint separation; the witness bound then supplies image diameter at least 4, so no separate surjectivity proof is required.

New module: `formalization/weighted/QuadraticConnectedInverseDiameter.lean`, in particular `quadratic_connected_inverse_witness`, `quadratic_iterate_connected_inverse_witness`, `quadratic_iterate_connected_inverse_bound`, and `chebyshev_sharp_normalization`. The theorem `quadratic_side_inverse_power_bound` in the signed-transport module applies this exact bound to side impressions using the actual Böttcher covariance. No derivative lower bound is required, even at critical fibers.

The quantitative inequality degenerates with increasing clock n, and therefore does not provide uniform all-scale inverse shrinking from a merely fixed small target diameter. A target diameter of order exp(−κ 2^n) would only give a fixed upper bound of order 4 exp(−κ), not convergence to zero without stronger decay. This is a limitation of the sharp worst-case estimate, not a counterexample to the actual native dynamics.

### Additional boundary and validation

The new endpoint interface does not prove that an opposite-side seed exists in every general native endpoint grand orbit, nor that every physical end is singleton, nor that its exterior trace is the exact native one. The original audit's restricted primitive class already verifies its particular portrait seeds; the general setting still requires a source-level census and realization. The signed theorem assumes a genuine coordinate lift satisfying the positive-height equation; the construction of the Böttcher map is not formalized here. No conjecture or ledger status promotion is requested. All new Lean declarations are candidates pending successful exact-head CI and transitive dependency audit; local Lean and network git are unavailable. 

### Third pass: eliminate the independent opposite-side seed on real self-reflecting grand orbits

For real c and connected filled Julia set, uniqueness of the normalized Böttcher coordinate implies ψ(-θ,h)=conj ψ(θ,h) at positive height: conjugating the normalized coordinate preserves both its functional equation and its normalization at infinity. The Lean interface consumes precisely this identity, not an assumed extension to height zero. For a continuous involution J respecting that identity, the reflection (θ,h)↦(-θ,h) sends the left wedge to the right wedge and conversely. Continuity sends closure into closure of the image; the involution gives the reverse inclusion. Thus J(I_s(θ))=I_{-s}(-θ) exactly, without a compactness assumption for the covariance itself.

If θ and -θ belong to the same doubling grand orbit, a singleton I_s(θ) supplies a singleton I_{-s}(-θ) by reflection; grand-orbit transport then gives the missing sign at θ. The common radial cluster forces the two singleton values at θ to agree. In particular, one retained side of a singleton physical end now suffices, with no separately proved opposite-side seed. The value of the reflected seed can differ from the original; the grand-orbit argument does not identify different angles.

The retained sign can itself be derived from local sector geometry. Suppose at every depth i the lifted angular footprint A_i contains a closed nondegenerate interval [l_i,u_i] containing θ. Each level admits at least one positive one-sided interval at θ; intersect its width with H_i>0 to obtain the corresponding retained side wedge. The two permitted-sign sets are nonempty and decreasing by nesting of A_i and H_i. Their intersection is nonempty because there are only two signs (otherwise take the maximum of the first missing depths). No consistent labeling of sectors or uniform lower interval width is needed. Combining the persistent sign with singleton physical trace closure gives the seed automatically.

Arithmetic certificate: for θ=p/(2^a q), integer p, nonzero integer q and a≥0, if 2^t+1=j q for integers j and t≥0, then

  2^(a+t) θ = 2^a (-θ)+j p.

This is an exact grand-orbit relation, formalized in division-free form. For q=3 take t=1,j=1; it covers every dyadic pullback of the source period-two dividing angles 1/3 and 2/3, including arbitrarily deep precritical endpoints, not just a bounded numerical test. Consequently every such surviving angle of a singleton physical end with nondegenerate sector intervals has full singleton impression under the real chart hypotheses. The native November 26 q=2 example and its already-proved two-sided conclusion are prior work; the new theorem eliminates the *independent* second seed and applies to any real symmetric chart meeting these explicit hypotheses, without the primitive-cycle assumption in the endpoint step itself. It does not establish physical pointness for new native classes.

For arbitrary rational inventories there is an exact finite signed census. Remove the dyadic part of a reduced denominator by doubling. The remaining angle has odd denominator q; doubling permutes the reduced numerators modulo q. Two rational angles are grand-orbit equivalent iff their eventual periodic doubling cycles coincide (each cycle has at most q elements). Label a seed by its cycle and sign; if real symmetry is available, add the reflected cycle with opposite sign. A target is certified by these transport operations exactly when both its signed classes have a seed. For a reduced odd denominator q, self-reflection occurs iff 2^t ≡ -1 mod q for some t≥0: invertibility of 2 modulo q and coprimality of the numerator cancel all preperiod clocks. The exact test visits at most q residues. This condition is not automatic: for q=7 the powers of 2 are 1,2,4 and omit -1=6; the cycles of 1/7 and 6/7 differ. This is an obstruction to the one-seed reflection *route*, not a counterexample to full impression pointness.

Lean module `formalization/weighted/PrimeEndReflectionSeeds.lean`: `reflected_side_image`, `conjugate_side_impression`, `self_reflecting_full_of_one_seed`, `persistent_side_of_nondegenerate_sectors`, `self_reflection_rational_certificate`, `thirds_dyadic_reflection`, `endpoint_full_of_self_reflecting_sectors`, `endpoint_full_of_dyadic_thirds` and the supporting interval/reflection lemmas. It imports the signed transport module. An exact standalone check `python3 contributions/compact_prime_end_correspondence_20261209/check_signed_seed_census.py` exercises the rational criterion, full signed cycle inventory, all dyadic-third preimages through depth 12, and the denominator-seven obstruction. It proves no geometric seed exists and claims no new Julia-set or MLC case. The finite check only validates its explicitly supplied arithmetic inputs; the all-depth thirds statement is proved symbolically above. Classical source guard: periodic ray landing is not full impression pointness in general; see Blokh–Oversteegen, *The Julia sets of basic uniCremer polynomials of arbitrary degree*, arXiv:0809.1071, Lemma 5.3 (for their red-dwarf class; no assertion of its existence in a native decoration). 

Remaining gap: prove actual native singleton physical ends and nondegenerate sector representation in new geometric classes. For nonreal parameters or rational grand orbits not self-reflecting, an independent opposite-side seed (or a different geometric argument) remains necessary for this method. The Lean candidate assumes the actual positive-height conjugation identity and does not prove Böttcher existence or uniqueness. No ledger promotion. Kernel compilation remains pending; earlier runs were superseded by branch updates.

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION; PrimeEndImpressionDecomposition.lean (exterior_impression_decomposition and restricted_impression_nonempty); PrimeEndSectorFilters.lean (trace, wedge, quadratic_iterate_connected_fiber); PrimeEndSectorImpressions.lean (nested_impression_connected, quadratic_cofinal_impression_covariance); PrimeEndSignedTransport.lean (signed wedge transport and grand-orbit seeds); SaturatedTelescope.lean (quadratic_orbit_continuous, quadratic_orbit_add); Mathlib metric closure, compact products, continuous projections and preconnected closed-cover characterization. Earlier native source work: research/independent_audits/decoration_end_cofinality_20261126/NOTE.md and contributions/prime_end_impression_decomposition_20261126/NOTE.md.

## Boundary

This is a conditional topological theorem about the exact exterior trace interface, not a construction of the Böttcher chart, proof of native sector realization, or proof that restricted one-sided impressions equal unrestricted ordinary impressions. It neither proves exact overlap chains at infinite rank nor identifies different ideal points with each other. The compact initial physical closure and native trace representation remain explicit. No ledger status change requested; MLC and the general cofinality/whole-impression obligation remain open.

## Attribution

Builds on the archive's November 26 localized-impression decomposition and finite contact theorem, the Kahn–Lyubich direct-decoration framework as analyzed there, and Mathlib. No priority claim about the general topological argument and no human review.
