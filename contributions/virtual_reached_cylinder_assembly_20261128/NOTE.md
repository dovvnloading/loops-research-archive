---
ledger: VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="virtual-reached-cylinder-assembly-20261128"></a>

# Anchored native equal-clock component recognition and enlargement decomposition

Ledger statement (unchanged):

> After an actual target base is typed or uniquely selected, every demanded finite-cylinder branch image has the open pullback component forced by INTERIOR_PULLBACK_COMPONENT_FORCING, and that reached localized component, or the globally identical component justified by the Jordan-disk component lemma, is one of the declared equal-depth target cylinders at every proof-used intermediate iterate with complete metadata and enlargement stability.

## Claim

For the literal complex quadratic, the geometric component-exhaustion clause for an independently declared equal-clock Jordan-cylinder family can be discharged by one propagated point of each demanded branch, together with the declared cylinder's inclusion in the authorized localization. This additionally forces exact equality of the localized and global components, certified local projection order one throughout the reached image, and the exact restriction/no-merger identity on every nested same-clock enlargement edge. It requires neither global postcritical avoidance, properness of the entire localization, nor enumeration of an inverse fiber. The remaining source-facing predicate is marked anchor authorization. This is a proposed partial decomposition, not a proof of that predicate.

## Evidence

### 1. Clause audit and actual objects

Use the actual data of [finite-cylinder commuting lift, Sections 2, 4 and 5](../../research/mlc_unified/finite_cylinder_commuting_lift.md): an actual quadratic f, a source inverse h_w^{-1}=phi_w on the connected root branch A, the equal exponent N=qm, and a proof-used intermediate time j. Fix once a point a in each nonempty source root A (one may use the same a at every intermediate time of that source). After typing the target P_tau, set V=int P_tau and L=U_{tau,m}. The root typing is f^j(A) subset V. The source branch image is literally R=f^j(phi_w(A)), and its anchor is b=f^j(phi_w(a)). These are not new symbolic addresses. Each declared target cylinder Q_v is the source's actual closed piece, not a component constructed in this PR. Its given homeomorphism of Jordan disks restricts to an actual homeomorphism int Q_v -> V under f^N, with the boundary/interior identification used in source Lemma 4.2. The structure Stage in the Lean file represents exactly these supplied stage data; its section equation and projection equation enforce the actual polynomial, not a formal clock. In the purely global convention set L=the entire plane.

The ledger clauses and earlier evidence are as follows.

| Clause | Already merged result and precise scope |
|---|---|
| Typed target, actual connected image, equal clock | #160, written Section 4.1 constructs the reached images for typed proper root chains; #187 QuadraticCriticalWindow.reached_projection_identity and reached_fiber_bijOn give the actual algebra and pre-root fiber transport. The present stage theorem invokes the former, with the connected inverse chart. |
| Reached localized/global component and membership | #195 QuadraticCylinderCensus.proper_localization_component_global and quadratic_localized_census give recognition and a whole single-fiber exhaustion test. #213 QuadraticEnlargementDegree.proper_piece_family_eq_census and mergerCensus_unique_connected_image recognize proper pieces and actual component addresses within an enlarged component. Neither supplies the declared native word. Here a single propagated source point is used for each demanded image, with the properness coming from the declared actual homeomorphism. |
| Critical values, degrees and proof-used intermediate stages | #199 QuadraticCriticalFiberCensus.globalFiber_card_exact and localFiber_signed_count count distinct roots with critical corrections. #204 QuadraticCylinderRamification.quadratic_critical_hit_noninjective and quadratic_prefix_component_image handle every actual intermediate prefix, including nonregular targets. #210 QuadraticComponentFiberDegree.quadratic_component_fiber_card_exact and quadratic_component_univalent_iff_regular_card_one give rank and univalence. #218 QuadraticLocalRamification.localMultiplicity_exact_order, localMultiplicity_eq_one_iff, localMultiplicity_add and quadratic_component_weighted_fiber_degree give exact local order and weighted degree. These do not choose a native marked cylinder. The new order-one theorem invokes #204 and #218 on the recognized actual component, at every point. |
| Enlargement stability | #160 proves fixed-chart collision-class stability, #204 critical merger criterion, #210 quadratic_enlargement_no_merger_iff_fiber_eq, #213 mergerCensus_complete_iff_degree, and #218 mergerCensus_complete_iff_weighted_degree. For same-clock nested reached images and typed bases we now obtain exact restriction of the independently declared selected pieces, not merely equality of cardinalities or an eventual stable tail. |
| Complete marks, demand and authorized enlargement | No merged theorem constructs the required source-defined authorized words, protected access/obstacle/relative-cover and terminal records or the demand-bijective enlargement morphisms. These are left in the remaining predicate, not inferred from degree. |

The closed nonmerged #228 (inverse atlas) and #244 (eventual stabilization) were also read with their independent referee comments. Both passed Lean integrity checks but were rejected on native identification/novelty. This submission does not construct a new inverse atlas or discard an initial segment of an enlargement. #160's explicit native period-three critical window was accepted only as partial: it does not certify a two-step virtual chain and a mandatory Wave demand. We do not call it a counterexample to the demand-qualified ledger.

### 2. Proved geometric substatements

Lean module: [VirtualReachedCylinderAssembly.lean](../../formalization/weighted/VirtualReachedCylinderAssembly.lean). The names are registered.

1. stage_anchor_mem and stage_forced_component: b is an actual point of R, which is connected, and commutation puts R in f^{-N}(V). The forced global component is the one at b.
2. stage_projection_maps, stage_projection_injective and stage_declared_global: any independently declared cylinder interior D containing any x is exactly the ambient pullback component at x. The properness of f^N:D->V is derived from its given homeomorphism, rather than assumed of L. Apply the merged proper-localization theorem to D itself. Because D is connected, its component at x is all of D.
3. stage_anchored_iff_exhausted: if b lies in D and D lies in L, the forced global component equals D; the actual connected reached image lies in that component. By monotonicity of components the forced component of f^{-N}(V) intersect L lies in D; by connectedness of D and its containment in that localization it also contains D. Conversely the full exhaustion clause implies the point and localization checks. This tests exactly the demanded image, rather than imposing a census covering unused components of the whole localization. It works even when L is not a proper open localization.
4. stage_selected_projection_order_one: actual critical-hit noninjectivity on the open declared target would contradict its actual homeomorphism. Thus every point in R has exact certified local order one for the equal-clock projection. Ordered root/forward branch chronology and the protected marks are not replaced by this scalar.
5. univalent_enlargement_restriction and stage_nested_enlargement: let U subset V be nested actual target interiors, with unchanged N and nested actual reached images. The old anchor belongs to the newly selected cylinder. Both selected interiors are global components at the old anchor. Over y=f^N(b) the enlarged component contains exactly the old anchor, since f^N is injective there. The old fiber is included in the enlarged one and contains the anchor. Hence their actual fibers are equal. Apply #210's arbitrary-anchor no-merger equivalence to get D_new intersect f^{-N}(U)=D_old. This forces an exact restriction on the actual declared components; two different old components cannot merge into a common univalent declared new cylinder. There is no regular-target assumption, no global degree counting, and no requirement that all other components be univalent.
6. native_reached_decomposition assembles the above, at every demanded index (not merely the final return), as an equivalence between NativeMarkedAnchorAuthorization and NativeReachedExhaustion for every predicate on the same word selector. NativeReachedExhaustion includes actual image containment, local and global component equality, exact local projection order, and the exact restriction identity for every nested same-clock pair. In particular the geometric conclusions are not fields in the input or in the residual. The source-to-Lean substitution is the literal A, phi_w, N, j, V, L, Q_v above.

### 3. The remaining source-facing statement

**Native marked anchor authorization.** For each demanded actual typed stage of each realized finite virtual prefix, select a declared word v such that the single actual point b=f^j(phi_w(a)) belongs to int Q_v and int Q_v lies in the authorized localization. On this same choice of words supply the complete source-defined native marks and enlargement compatibility: actual chronological/sheet/access/obstacle/localization/terminal metadata, the required agreement of addresses on authorized final-root enlargements (or explicit first actual collision), and the required proof-use/demand inventory and its transport. For enlargement edges not known to be literal nested same-clock inclusions, the native marked analytic identification and geometric comparison must also be certified. The Lean predicate mark is universally quantified, not presumed true or defined to be component exhaustion; in applying the theorem it stands for these remaining actual source assertions. It does not implement the source's prime-end or Wave types, which are not supplied in the archived Lean interfaces for this obligation.

This is a point-level certificate, strictly less geometric work than proving that the complete reached localized component is a declared cylinder at every stage. It does not assert a point belongs to a component defined from itself: membership is in the independently declared Q_v. One may use the same root point for all intermediate stages of a given source branch. It is not a certificate that every virtual block supplies these points and marks. In particular no new authorization is obtained by labeling all global inverse components.

### 4. Verification

The connected GitHub session can push commits and inspect CI, but this local container has no Lean, Lake, GitHub CLI, or networked repository checkout. The existing weighted Lean workflow and unchanged transitive dependency audit must compile and verify the exact submitted head; the contribution-intake workflow runs the base-branch contribution checker. Registrations follow the documented lean-add transformation (performed via the GitHub API because a local checkout is unavailable). No new workflow, checker, or status-file edits.

## Dependencies

Closed ledger prerequisites: DIRECT_DECORATION_PULLBACK_COMPACTIFICATION, FIXED_BASE_CONNECTED_IMAGE_TARGET_UNIQUENESS, INTERIOR_PULLBACK_COMPONENT_FORCING. Direct Lean dependencies: QuadraticLocalRamification, QuadraticCriticalWindow, QuadraticCylinderCensus, QuadraticCylinderRamification, QuadraticComponentFiberDegree and their existing imports. The proof uses actual Mathlib complex topology and homeomorphism/properness results. No assumption of any downstream open ledger row or MLC. Prior partial contributions #160, #187, #195, #199, #204, #210, #213, #218 are credited and distinguished above.

## Boundary

Keep VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION open. The component-level assembly is a conditional decomposition of the geometric clauses; the single source-facing marked anchor authorization remains open. In particular this PR does not produce the demanded native virtual family, realize its complete marked predicate in Lean, certify non-nested or collision-qualified enlargements, or establish a two-step virtual counterexample. The source currently leaves the actual intermediate selector, the frozen virtual demand and protected metadata unconstructed; the theorem cannot assume these away. No H1-H4, UPTCR or MLC promotion. The precise source-facing residual is as stated in Section 3, not an assertion that a formal predicate already implements the entire Wave semantics. This note does not claim verification before the new head's CI.

## Attribution

Builds on the eight merged contributions and both closed referee-reviewed attempts. Native geometry is taken from the repository's source-locked direct-decoration compactification and finite-cylinder commuting lift, including the Kahn-Lyubich decoration puzzle (arXiv:math/0609046, Section 2.1, Lemma 2.1). The new code and note were prepared by OpenAI ChatGPT GPT-6.2; no human verification or priority claim.
