---
ledger: DIRECT_DECORATION_END_PRIME_END_COFINALITY
result: partial
ai: OpenAI ChatGPT GPT-6.2 (mathematical argument, proof development, Lean and integration)
human_review: none
---

<a id="decoration-two-sided-impressions-20261209"></a>

# Exact two-sided endpoint impression transport in local exterior coordinates

## Claim

For a locally unwrapped angular-height chart centered at a marked ray, retain the radial line in BOTH angular sides. A continuous physical map with the local positive affine exterior identity transports each side impression **onto** the corresponding side impression. The full impression is the union of the two side impressions, without requiring the full puzzle trace to be cofinal at a single prime end. For the actual quadratic iterate, two singleton seed sides at potentially different rays propagate to a full singleton impression at a common target ray; a singleton full target impression pulls back at a common radial landing point when the two source side impressions are preconnected.

This formalizes the transport and assembly portion of Section 4 of the November 26 audit, not the universal ledger obligation. Base main: bd147216165eb9f6e7a7a8fe8197e2597996128d.

## Evidence

Candidate Lean source: `formalization/weighted/DecorationTwoSidedImpressions.lean`, namespace `DecorationTwoSidedImpressions`. Eight public theorems.

Write the centered exterior coordinates as (t,h) in R x R, h>0. For r>0 define W_-(r) by |t|<r, 0<h<r, t<=0; W_+(r) is the same with t>=0. The radial line is retained, so no continuity at the ideal boundary is needed to cover the ordinary wedge. For a coordinate map psi let I_b(psi) be the intersection over positive r of the physical closures of psi(W_b(r)).

1. `sideWedge_mono`, `sideWedges_union`: exact nesting and full wedge coverage. 
2. `dilation_image_sideWedge`: for s>0, D_s(t,h)=(st,sh) maps W_b(r) **onto** W_b(sr); the explicit reverse witness is (t/s,h/s). This keeps orientation and all points of the radial line.
3. `full_impression_eq_two_sides`: closure distributes over a two-set union. If a point of the full impression were missing from both sides, choose one excluding radius for each side. At their minimum it is missing from the full closure, a contradiction. The reverse inclusions are immediate.
4. `side_impression_eq_iInter`: any cofinal positive radius family gives the same intersection.
5. `side_impression_covariance`: suppose f is continuous, the closure of psi(W_b(R)) is compact, and f(psi(p))=chi(D_s p) for every p in W_b(R), with s,R>0. For each 0<r<=R the exact dilation identity implies f(psi(W_b(r)))=chi(W_b(sr)). Continuous image commutes with these compact closures and their decreasing directed intersection (existing directed_image_intersection). The radii sr are cofinal, so f(I_b(psi))=I_b(chi). No global univalence or boundary extension is used.
6. `quadratic_full_impression_of_two_seed_sides`: specialize f to the actual quadratic orbit at clock n_b and s=2^n_b. Each seed side {v_b} maps to {z}; the clocks and seed charts may differ with sign. Both target sides are {z}, so the full target impression is {z}. In the audited rotation portrait the two seeds are the opposite inside sides of the critical sector; the cyclic ray action is what must supply the two clocks.
7. `quadratic_full_impression_pullback`: if the full target is {f_c^n(z)}, covariance maps each preconnected source side into that singleton. The existing quadratic_iterate_connected_fiber theorem forces all points of each side to equal z, since z is assumed to be in both sides. The full union is {z}. This does not infer a missing radial landing or preconnectedness from a one-sided puzzle trace.

The proof treats closed angular sides at positive height. In a continuous genuine Böttcher chart the strict angular half-wedge has the same physical closure as its radial-inclusive version, since a radial point at any fixed h>0 is approached from the chosen sign. The ordinary chart on the circle must be locally unwrapped with radius small enough to avoid wrap-around; the stated local identity is exactly the positive-height Böttcher identity on that lift. No assertion of an unrestricted real lift of the circle map is made.

The written argument is complete under its stated hypotheses. The Lean source is a candidate until kernel checks pass: the chat runtime has no Lean, Lake, gh or network git access, so I registered the module using the same three index edits as contribute.py lean-add and pushed it via the GitHub connector. Reproduce: cd formalization/weighted && lake build DecorationTwoSidedImpressions. Run contribution intake and the exact-head weighted build/axiom audit. No local compiler or intake execution is claimed.

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION; `PrimeEndSectorFilters.lean` (quadratic_iterate_connected_fiber and wedge), `PrimeEndSectorImpressions.lean` (image_closure_eq_compact), `PrimeEndImpressionDecomposition.lean` (fullImpression), `LeastSaturatedCarrier.lean` (directed_image_intersection). Source: research/independent_audits/decoration_end_cofinality_20261126/NOTE.md, Sections 3–4, and contributions/prime_end_impression_decomposition_20261126/NOTE.md. The latter supplies the earlier angular decomposition and finite landing theorem; this packet derives the needed cofinal image law from local affine transport and separates the two seed signs.

## Boundary

The native actual Böttcher chart, sector/portrait binding, opposite singleton seed sides, compact source closures, source preconnectedness, common radial landing, and actual local affine law have not all been constructed here for arbitrary direct-decoration addresses. In the original source class these are the geometric inputs of Section 4; extending them beyond that class remains open. This does not identify the whole trace with a single prime-end filter, equate different prime ends, prove the universal full impression/end-fiber equality, establish protection or advance a ledger status. No claim of H1–H4 or MLC.

## Attribution

Mathematical formalization of the endpoint proof mechanism in the archive's November 26 direct-decoration audit, using Mathlib and earlier archive Lean theorems. AI-generated proof and integration by OpenAI ChatGPT GPT-6.2; no human review or claim of worldwide mathematical originality.
