---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_MISSED_CONTACT
result: partial
ai: OpenAI GPT-6.2
human_review: none
---

# Draft investigation of native same-end marking and selected covering lift

## Claim

**Unfinished draft only. No new theorem, counterexample, strict decomposition, or ledger promotion is claimed.** The requested mathematical result has not been established.

## Evidence

### Prior work used, not reproved

- [Merged #316](https://github.com/dovvnloading/loops-research-archive/pull/316): common-limit covariance for the actual mixed projections, and the physical-root selection theorem.
- [#328](https://github.com/dovvnloading/loops-research-archive/pull/328) and [#337](https://github.com/dovvnloading/loops-research-archive/pull/337): relative fixed-cutpoint impression singleton and connected native root.
- [Closed #338](https://github.com/dovvnloading/loops-research-archive/pull/338), head d9f63854a2462b74fb68714243ea19ece0d2bb1d: recognition of an actual connected covering interval anchored in Q_n, uniqueness of that lift, and the implication selection_excludes_missed_contact. The referee correctly rejects the complementary real-slit split as an equivalent restriction on the missed-contact domain.
- [Draft #343](https://github.com/dovvnloading/loops-research-archive/pull/343): the terminal-depth checkpoint likewise leaves the entire missed-contact domain open.

### Remaining source identification

The exact target is the strict-prefix row in ledger.json, 1 <= n < b+2. In the actual Kahn tower use the successive proper covering images of the very same endpoint tail, with carrier P_j^{-1}(T) at stage j, and the physical maps I_j. The filled graph and common-limit identities are those already established in #316 and research/mlc_unified/pql_iterate_filled_graph_naturality.md. Do not assign arbitrary ideal endpoints to the mixed projections.

The investigation tested whether the geometric immersion marking could give a stagewise confinement argument across the dividing fixed point. Relevant existing results are:

- research/independent_audits/stationary_nonlc_predecessor_lift_20261126/NOTE.md, section 4 (physical connectedness of punctured limb intersections), and section 6 (physical separator, not a proof-used access).
- research/independent_audits/kkl_native_vertex_preimage_gate_localization_20261106.md, Corollary 3.3 (regular-star local gate atlas, conditional on that geometry).
- research/independent_audits/kkl_native_critical_gate_prime_end_20261106.md, Theorem 3.1 (imported geometric attachment formula, including entire attached boundaries).
- research/independent_audits/issue40_monotone_model_prime_end_bridge_20261124.md (conditional saturated-carrier contour transfer).
- research/independent_audits/immersion_mark_resolution_20261124/NOTE.md and research/independent_audits/native_mark_attack_20261124/NOTE.md (embedded slit marking and its proper-path conventions).
- research/independent_audits/issue40_canonical_localization_uniqueness_failure_20261124.md (literal maximal-subset pullback is not the geometric marking).

The candidate proof would have to show that the original declaration for the specified end selects an actual geometric mark confined to the relevant open limb sector at each mixed level, including all components added by the immersion pullback. The proper covering then transports that same end, and the #338 recognition theorem would finish the argument. One cannot substitute membership in the independently anchored covering interval for the original declaration. In particular, the source statement of PUS_H in research/mlc_unified/kkl_stationary_n2_selected_predecessor_endpoint.md, section 7, does not furnish the needed declaration-to-access relation; the sufficient EGC_H realization is separate and open. See also research/mlc_unified/kkl_stationary_retained_realization_source_audit.md, section 6, on the difference between an interval itinerary and an actual retained occurrence.

No proof of that binding was obtained. No admissible opposite-limb end with the full central marking was found. The wrong-sheet real example is already excluded by the geometric mark test in #338; overlapping literal A.3.2 labels are not a substitute for native geometric marking.

## Dependencies

KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN; KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN; PQL_ITERATE_FILLED_GRAPH_NATURALITY; KKL_IDEAL_PULLBACK_NATIVE (geometric formula only). No open obligation is asserted as an available theorem.

## Boundary

This is a work checkpoint, not a contribution for review. No new Lean file has been added. Local Lean and a networked checkout were unavailable; no local contribute.py check or new kernel proof is claimed. The draft remains open; no ledger status change and no request for review. In particular no further case split that leaves the entire missed-contact domain has been submitted.

## Attribution

The cited archive and earlier pull requests supply all prior results. No human review.
