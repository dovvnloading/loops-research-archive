---
ledger: KKL_BOUNDED_VISITS_INTERVAL_GROWTH_REPAIR
result: partial
ai: ChatGPT GPT-6.2 (OpenAI)
human_review: none
---

# Non-LC canonical native pullbacks: fiber-local admissibility and forced inner saturation

<a id="kkl-nonlc-factorization-20261129"></a>

## Claim

On a canonical primitive localization of an ordinary connected quadratic-like parent, take the actual next-stage native carrier and its full preimage in their **saturated Kiwi lift realization** (the precise geometry in §1 below). The physical filled set need not be locally connected. Use the A.3.2 universal singleton-restriction test; the restriction family must contain all maximal proper parametrized lifts, whether indexed by occurrence or regarded as paths, or included in the broader raw-trace family. Do not assume greatestness, equality with the geometric component-union formula, or connectedness of the output.

Then the admissibility test on actual inner ideal subsets decomposes over the model-access fibers. In particular every inclusion-maximal admissible pullback of any set containing the inverse image of a model interval contains the entire geometric model-predicted block. Along every sequence of such maximal choices followed by the actual degree-two covering, the physical inner contour contains the lifted model orbit. Starting with any original nonempty marked multi-interval, the inner contour eventually becomes full and stays full, if the iterates exist. Thus there is **no proper periodic inner interval even if one discards the extraneous outer ideal points** of the raw operation. The proof is valid for non-LC full inverse-image carriers and does not ask for a path in an attached wild continuum joining a landing to its root.

This is a new lower comparison for the actual path predicate, not a proof of exact factorization of its maximal subset. That stronger equality is already contradicted in an actual canonical locally connected example. The remaining identification of the particular physical source's lift with the saturated Kiwi realization, and other (not necessarily infinite-sheeted) immersion presentations, are expressly outside the result. No global status change is claimed.

## Evidence

### 0. Prior work and the scope correction

Read in full the [referee decision on #336](https://github.com/dovvnloading/loops-research-archive/pull/336#issuecomment-7254749858) and the three cited audits:

* [ambient-angle exactness, 24 November](../../research/independent_audits/issue40_ambient_angle_exactness_20261124.md), Theorems 1–3 and Corollary 4;
* [native marked realization and local gates, 24 November](../../research/independent_audits/issue40_native_marked_realization_local_gates_20261124.md), §§1–5;
* [native mark attack, 24 November](../../research/independent_audits/native_mark_attack_20261124/NOTE.md), especially §§3–4.

The first already proves nested model dendrite collapse, coherence and saturation. The second already proves the conditional saturated Kiwi cut/covering correspondence and the model-candidate's **admissibility** without assuming the full Prop. 6.5 union formula, and proves greatestness in the embedded LC setting. The third deals with both maximal-component conventions in the real slit. None of these results is re-proved here. In particular it is not enough to establish admissibility of a candidate and then silently infer its inclusion in an inclusion-maximal subset.

There is a second obstacle, independent of non-LC: the source's printed A.3.2 quantifies over all proper target paths and takes a maximal **subset**, not a connected interval. The [canonical-localization uniqueness failure audit](../../research/independent_audits/issue40_canonical_localization_uniqueness_failure_20261124.md), §§0–4, gives the actual 3/9-tip example with infinite exterior sheet multiplicity, failure of maximality of the geometric block, and the exact raw greatest-set formula for the slit. That example has trivial model fibers. Therefore failure of exact factorization is not evidence of an access split by a nontrivial Kiwi fiber, and does not itself exhibit a periodic proper interval.

The new argument uses the exterior multiplicity in the canonical localization positively: it localizes every **unique** restriction to one model host fiber, even in the non-LC case. We then prove a union-admissibility theorem for arbitrary physical sets, yielding containment in **every** maximal choice. This step was absent from the cited audits; the general non-LC local-gate note explicitly stopped at admissibility.

### 1. Physical and model setup; exact trust boundary

Use KKL, *MLC for parabolically bounded primitive renormalization*, arXiv:2606.27272v1, §§2.1–2.5, 6.1, A.1 and A.3.2–A.3.4 (https://arxiv.org/html/2606.27272v1). The native stage is the canonical first primitive renormalization of an ordinary connected quadratic-like parent of a quadratic polynomial, with a next prime primitive renormalization. Its actual domains are the localized disks V,V', its immersion iota, and its degree-two map g; we do not replace the immersion globally by the same-filled-set quadratic-like germ.

Write K_t and K_s for the distinguished target/source filled continua, identified with a single physical continuum K by iota on the embedded neighborhood of the filled sets. Let A=T and B=T' (the latter viewed in K by this same local identification). Work in the explicit full inverse-image realization of the non-LC carrier: under the plane monotone Kiwi projection p of the straightened germ, A=p^{-1}(A0), B=p^{-1}(B0), where A0 is the model Hubbard hull of the geometric little-Julia cycle, K0 the model filled dendrite, and B0=P0^{-1}(A0) is its full preimage under the degree-two model P0. In particular A⊂B⊂K, with the actual source covering from V' minus T' to V minus T. The locally connected case has p=id, but the proof below does not assume this. The full inverse-image realization is the geometry described in the November 24 local-gate note, §1. The identification of an arbitrary named KKL non-LC lift with this particular saturated lift is not inferred merely from the source's short instruction to lift the model objects.

Use the archived [saturated-carrier prime-end transfer](../../research/independent_audits/issue40_monotone_model_prime_end_bridge_20261124.md), Theorems 1 and 3, and Corollary 2, and the local-gate note §§1–3. In the specified realization these supply continuous onto monotone degree-one maps m_A:C_A→C_A0 and m_B:C_B→C_B0 from the actual inner prime-end circles (not planar landing sets) and the covering square m_A G = G0 m_B, with G=g_* on C_B and G0 the model covering of the same degree. For every subset Z of C_B0, equal positive covering degrees give the exact fiber-transport formula

    G(m_B^{-1}(Z)) = m_A^{-1}(G0(Z)).                 (C)

This is the covering comparison of the local-gate note §5, not its disputed immersion formula (4.1). The original finite cuts lift singly in this realization because their model landings have finite forward orbit and singleton physical fibers; original marked open multi-intervals are the preimages of corresponding model open multi-intervals, including punctured circles. These are the already archived geometric results, with their precise saturation and marking-identification hypotheses retained. We assume neither the four-gate comparison for iota^* nor Proposition 6.5 or 6.6.

Write r=r_(B0,A0) for the model collapse and Phi0(S)=G0(r^{-1}(S)). The ambient-angle exactness audit supplies eventual saturation of every nonempty open model interval under Phi0. We will use its Corollary 4 as it stands.

### 2. Canonical sheet multiplicity implies locality of the actual singleton tests

The proved ledger rows KL_LOCALIZATION_SUBGROUP_REFLECTION_CRITERION, KL_CANONICAL_LOCALIZATION_FORCED_COLLISION and KL_LOCALIZATION_SHEET_RESOLUTION_FACTORIZATION supply the actual canonical exterior sheet factorization. The uniqueness-failure audit, §§1–2, explains its consequence for the tree annuli: the canonical immersion on V' minus K_s is an infinite-sheeted covering of the exterior image component W, which includes a punctured neighborhood of K_t. In the canonical ordinary primitive parent the excess preimage component has a peripheral loop killed in the target, and all powers have distinct windings in the source subgroup. This argument concerns the full plane continua and covers; it requires no landing or local connectivity. The audit's endpoint lemma gives properness of every maximal parametrized lift of a proper parent path in the annuli; it uses local inverse continuation and boundary uniqueness, not local connectivity. Thus any proper target path meeting W has infinitely many distinct proper restrictions, also as a set of paths modulo reparameterization (see §2 of that audit for why finitely many occurrences on a single path cannot exhaust the fiber over an exterior point).

It follows, for **every** parent gamma having a singleton proper restriction delta, that delta is in K_s minus T' and gamma in K_t minus T. Indeed any point of delta outside K_s would have image in W. Once gamma meets K_t, leaving it must pass through W, since W contains a punctured neighborhood of K_t. This argument includes occurrence-indexed and unindexed maximal restrictions. For a larger trace family containing maximal lifts, through any point of a proposed restriction trace one can initiate a maximal lift of the parent; the endpoint lemma makes it proper. If that family is a singleton the unique restriction must also represent such a maximal lift. Under the literal all-trace reading the archived hairpin obstruction makes the test vacuous; we do not use vacuity to deduce a genuine marked action.

### 3. New non-LC whole-support locality (not merely endpoint comparison)

We first give an exact subordination test. On the ideal compactification of an annulus choose the universal strip cover. A proper path with both ideal endpoints on the inner circle has a continuous lift with two finite endpoint coordinates u,v on the same inner boundary line. Define its **support** on the inner circle to be the projection of the closed segment between u and v. This is independent of deck translate; it is a singleton for coincident lifted endpoints and can be the whole circle for a full winding. For any subset Y of the whole ideal boundary, the path is subordinate to Y exactly when its support is contained in the inner part of Y.

For sufficiency, any open neighborhood of Y contains the compact projected segment. In a sufficiently thin collar one can realize the lifted segment by a proper path, retaining the endpoints and the winding, including a small return hairpin if they coincide. Paths with the same lifted endpoints are relatively homotopic in the strip. For necessity, if an inner ideal point on the projected segment is missing from Y, take a neighborhood of Y in the union of two disjoint thin boundary collars, with a radial seam at that missing point removed from the inner collar. A representative cannot leave the inner collar, and no lift of it can cross that seam. This contradicts the prescribed lifted endpoints; if the missing point is an endpoint, subordination already fails by the endpoint condition. This works for arbitrary Y, not just open or connected sets.

Next construct two actual circle-valued angular functions. For H0=A0 or B0, the nested-dendrite collapse proof (ambient-angle note Theorem 1) exteriorizes H0 and collapses every group of attached components of K0 minus H0 to its old host angle by a continuous sphere map fixing the old unit disk, one-to-one near infinity. Composing with angular projection defines a continuous circle-valued function on the exterior of H0 minus infinity, of degree one. It is constant on every component of K0 minus H0 and extends to the old inner circle as its usual angular coordinate. Pull this function back by the physical plane projection p and the straightening/localized neighborhood identification. Since H=p^{-1}(H0), this produces continuous circle-valued functions L_A on the actual target annulus and L_B on the actual source annulus, each of degree one, extending to its inner prime-end circle as m_A and m_B, respectively. To define the functions globally on the annuli, extend the neighborhood chart by a plane homeomorphism outside a Jordan disk containing the respective distinguished filled set. No dynamical conjugacy outside K is needed. The continuity of the angular functions at the inner prime-end circles follows from Theorem 1 of the monotone prime-end transfer note, applied in the physical and model exterior coordinates. They are constant on the inverse images of the corresponding model components, whether or not the physical attached continua admit arcs.

Consider an actual singleton test (gamma,delta) from §2. The model image of gamma is in one connected component of K0 minus A0, and the image of delta in one of K0 minus B0; the latter component lies in the former because the immersion is the same physical embedding on K_s. Let a0,b0 be their respective model angular hosts. These are **angles, not merely root landings**. The nested-collapse coherence of ambient-angle Theorem 2 gives a0=r(b0): the B0-component is contained in the A0-component, and its B0-root's old coordinate limit is the A0-host (if that root lies outside A0, both are in the same A0-component). This is exactly the host agreement used in that theorem.

Thus L_A(gamma) and L_B(delta) are constant with values a0 and b0. Their degree-one real lifts are constant as well. On the inner lines, the lifts of L_A and L_B restrict to nondecreasing lifts of m_A and m_B. Hence the real endpoints of each lifted path have the same value under the corresponding nondecreasing map, and **every point between those two endpoints has that value**. Projecting back to the circles gives

    support(delta) ⊂ m_B^{-1}({b0}),
    support(gamma) ⊂ m_A^{-1}({r(b0)}).                (F)

This is not a planar landing assertion or a claim that nontrivial physical fibers contain no accesses. It controls the entire winding-sensitive support of every singleton proper restriction, so it remains valid when the endpoints within a physical fiber are different, or have wild impressions. In particular a unique restriction can never have a support straddling two different model-access fibers. This additional path-level assertion is what makes the following maximality step possible.

### 4. New maximality theorem for the original universal path predicate

Let X⊂C_A be arbitrary, and write Adm_X(Y) for the source's singleton test on an arbitrary source inner subset Y⊂C_B. By §3 this is precisely the assertion that, for every actual singleton pair (gamma,delta), inclusion support(delta)⊂Y implies support(gamma)⊂X. No marked-path filtering is applied before the test. Let S⊂C_A0 satisfy m_A^{-1}(S)⊂X and put Q(S)=m_B^{-1}(r^{-1}(S)).

First, (F) gives an exact factorization of the **admissibility predicate**:

    Adm_X(Y) iff Adm_X(Y intersect m_B^{-1}({b}))
                   for every b in C_B0.

The forward implication is restriction to a smaller subset; for the reverse, each test has its whole source support in a single fiber by (F).

Second, for **every** admissible Y, not necessarily connected or open, Y union Q(S) is admissible. To verify this, take a singleton test with source support in that union. Let b0 be its host from (F). If r(b0) belongs to S, the complete target support is contained in m_A^{-1}(S)⊂X, independently of Y. If r(b0) does not belong to S, the entire source fiber over b0 is disjoint from Q(S), hence the source support is contained in Y and the original admissibility supplies the conclusion.

Therefore inclusion-maximality alone forces

    Q(S) ⊂ Y  for EVERY inclusion-maximal Adm_X(Y).    (M)

This is stronger than the admissibility comparison in the earlier local-gate audit §4. Neither greatestness nor a monotonicity property of selected maximal sets has been assumed. No assertion that a maximal set exists for every arbitrary X is needed: a proposed periodic orbit necessarily supplies its choices at each step.

The argument also applies to the unrestricted whole-ideal-boundary definition: §2 puts both paths of every singleton test on the respective inner circles, so arbitrary outer points do not change admissibility. The inner part of any inclusion-maximal whole-boundary set is inclusion-maximal for the restricted inner test (a strict admissible inner enlargement would enlarge the original set). Thus (M) is a genuine inner-contour comparison, **not** an inference from the known extraneous-outer-circle defect. It holds even if the operation is explicitly restricted to inner sets.

### 4a. The exact maximal-subset factorization fails also in this non-LC realization

The whole-support result supplies a stronger obstruction than the single LC slit example. Let E_B be the set of old host angles of all components of K0 minus B0 on C_B0. The open complement of B0 in the locally connected model dendrite K0 is locally connected; its connected components are open in K0. Since K0 is a compact metric space, a fixed countable base contains a distinct nonempty basic open set in each component. There are thus at most countably many components and E_B is countable. This argument is on the model, not a count of actual components in a non-LC physical continuum. By §3 the whole support of every actual singleton restriction lies in a single fiber over E_B.

For every admissible Y, adjoining m_B^{-1}(C_B0 minus E_B) preserves admissibility: no singleton test can acquire its source support from the added set, since its entire support is in a fiber over E_B. Thus every inclusion-maximal Y contains **all physical accesses over every untested model angle**, independently of the target X.

Take a nonempty marked open model interval S whose complement contains an open interval (for instance any atom of a marking with at least two nonempty atoms). The open set r^{-1}(C_A0 minus closure(S)) is nonempty by continuity and surjectivity of the archived contour collapse. It is uncountable. Choose b in this open set outside the countable E_B. Surjectivity of m_B supplies an actual prime-end access x with m_B(x)=b. Then x lies in every maximal admissible pullback of X=m_A^{-1}(S), but x does not lie in the candidate geometric pullback Q(S). This is an actual access witness, not a model-only omitted edge. It works for any specified saturated canonical carrier in the above class, including non-LC carriers, without assuming that the access lands at a point. It does not assert that the fiber of b is nontrivial.

Moreover any two such maximal pullbacks share every untested fiber, even if the inputs are disjoint marked atoms. Consequently, whenever the relevant maxima exist, the printed unrestricted maximal-subset rule cannot yield the asserted disjoint partial marking here. This extends the November 24 canonical LC obstruction by replacing a countable physical host census with a countable **model** host census and transporting whole supports of actual paths. It is not a counterexample to nonperiodicity: the extra accesses enlarge the candidate rather than removing it, and §5 proves that such enlargement cannot produce a proper periodic orbit.

### 5. Actual nonreturn from (M), without exact immersion factorization

Take any sequence of existing physical inner states X_n, obtained by taking any inclusion-maximal A.3.2 pullback Y_n of X_n and pushing it by the genuine inner covering G; one may also take larger next states. For the set-theoretic comparison the universal admissibility predicate can be evaluated also on disconnected X_n; the printed A.3.2 defines its pullback only on connected target subsets. The assertion here is an over-relation encompassing every existing source-defined marked orbit, not an assertion that the source defines all disconnected inputs. No assumption of original marking or monotonicity at intermediate stages is needed for the over-relation. In the whole-boundary version take inner parts, as justified at the end of §4.

Choose a nonempty open model interval I_0 with m_A^{-1}(I_0)⊂X_0. For an original marked nonempty interval in the saturated lift realization this follows from the archived singleton-cut correspondence, which keeps the puncture for an open full turn. Set I_(n+1)=Phi0(I_n). If m_A^{-1}(I_n)⊂X_n, then (M), followed by the actual covering formula (C), gives

    m_A^{-1}(I_(n+1))
      = G(m_B^{-1}(r^{-1}(I_n)))
      ⊂ G(Y_n) ⊂ X_(n+1).

Induction gives the inclusion at all times. Corollary 4 of the ambient-angle audit makes I_N the whole model circle for some N and all subsequent times, since the model full circle is fixed. Thus X_n is the entire **physical inner circle** for all n≥N. If there were a positive-period orbit through a proper X_0, repeat the finite list of actual choices periodically. At a multiple of the period beyond N one would have X_0 equal to the whole physical inner circle. Contradiction.

This is a nonreturn theorem for the actual maximal-set test on the specified canonical physical geometry, not an assertion that the model operation equals the physical one. It works even when a raw output is not an original marked interval. In particular the already archived factorization failure on the canonical 3/9 slit does not give a periodic proper interval by the maximal-set reading: (M)–(5) preclude one even after the outer boundary is discarded. The result is not a new disproof of the original ledger row.

### 6. Lean and verification

[KKLNonLCFiberLocalMaximality.lean](../../formalization/weighted/KKLNonLCFiberLocalMaximality.lean) proves `admissible_iff_fiberwise`, `safe_block_union`, `every_maximal_contains_block`, `every_maximal_push_contains_model`, `arbitrary_maximal_orbit_contains_model`, `inner_saturation_of_maximal_orbit` and `no_proper_periodic_maximal_orbit`. It also proves `monotone_equal_on_span`, `projected_span_in_fiber`, `untested_fibers_forced`, `geometric_block_ne_maximal` and `maximal_pullbacks_share_untested`, recording the whole-support argument and the new exact-factorization obstruction in §4a. These use the actual singleton tests encoded by their support sets, the fiber locality (F) proved in §3, equal-degree covering transport (C), and the archived model saturation. The Lean orbit theorem does not assume the native lower inclusion or native no-periodicity. Its path and prime-end realization is written mathematics, not kernel-formalized complex analysis. No new proof of the earlier counting or model-saturation theorem is included. Lean and networked git are unavailable locally; registration follows contribute.py lean-add and CI is the compiler/intake judge.

## Dependencies

KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST; KKL_NATIVE_TERMINAL_HUBBARD_TREE; PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION; DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING; KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY; PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR; TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS; KL_LOCALIZATION_SUBGROUP_REFLECTION_CRITERION; KL_CANONICAL_LOCALIZATION_FORCED_COLLISION; KL_LOCALIZATION_SHEET_RESOLUTION_FACTORIZATION; PARAMETRIZED_PULLBACK_KKL_EXHAUSTION_NO_GO; DOUADY_HUBBARD_QL_EXTERNAL_PRIME_END_EXACTNESS. No open ledger row is taken as a theorem. The saturated-lift hypotheses of the already archived November 24 geometric comparison are explicitly retained as geometric scope conditions, not claimed for all native maps by a ledger import. The model transfer invokes Kiwi, Adv. Math. 184 (2004), 207–267, Theorems 2, 5.12–5.13, in the exact scope of the archive. The analytic endpoint lemma and canonical covering argument are cited to the existing November 24 audit. No import of Proposition 6.5, 6.6, or 6.9.

## Boundary

**Partial.** New: in the saturated model realization of canonical localizations, (F) proves locality for whole winding-sensitive supports of actual singleton restrictions even for non-LC physical continua; (M) forces the geometric block into every inclusion-maximal pullback independently of any maximal-set choice; the resulting actual inner comparison excludes a proper periodic orbit. This is a lower relation, not exact factorization, not a proof that pullbacks form a partial marking, and not a proof of existence of all maximal sets. The canonical sheet argument uses the actual global immersion, not an ordinary embedded substitute.

The §4a countability obstruction shows that exact geometric factorization of the unrestricted maximal-subset rule fails throughout the specified saturated canonical class whenever the input omits an open arc and maximal choices exist. This is not a proof that a fiber separates marked endpoint accesses, and no such separation is asserted. The universal source obligation cannot be marked closed by this result. The exact maximal-subset equality requested is incompatible with the archived canonical LC example, where the physical model projection is already the identity. That counterexample does not furnish a periodic proper interval, and our new lower theorem excludes one for the saturated canonical case. The source identification of arbitrary KKL non-LC lifts with the specified full inverse-image realization remains an independent unproved point (cf. the open KKL_STATIONARY_MONOTONE_FULL_LIFT_IDENTIFICATION). The proof also does not handle a general noncanonical immersion with some uniquely traversable exterior sheets. It does not silently infer source semantics from the maximal-lift reading; both trace and maximal-lift readings are discussed, and the result does not remedy the raw-trace degeneracy or the lack of a marking. In particular no full MLC claim is made. Proposed ledger treatment: review the new fiber-local maximality and consequent no-return subcase, leaving the universal native marking/action obligation open. If exact source factorization is required, it needs a corrected definition or additional path-selection hypothesis, not a proof by assuming it.

## Attribution

Kiwi and Kahn–Kapiamba–Lyubich; November 6 count audit §§3–4; November 24 ambient-angle, monotone-model, native local-gates, component and canonical-localization audits; referee #336. The new argument is the fiber-local support and maximal-set union step and its nonreturn consequence, not a priority claim about the old geometry.
