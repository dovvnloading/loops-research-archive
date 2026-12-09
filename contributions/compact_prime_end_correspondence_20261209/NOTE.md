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

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION; PrimeEndImpressionDecomposition.lean (exterior_impression_decomposition and restricted_impression_nonempty); PrimeEndSectorFilters.lean (trace, wedge); Mathlib metric closure, compact products, continuous projections and preconnected closed-cover characterization. Earlier native source work: research/independent_audits/decoration_end_cofinality_20261126/NOTE.md and contributions/prime_end_impression_decomposition_20261126/NOTE.md.

## Boundary

This is a conditional topological theorem about the exact exterior trace interface, not a construction of the Böttcher chart, proof of native sector realization, or proof that restricted one-sided impressions equal unrestricted ordinary impressions. It neither proves exact overlap chains at infinite rank nor identifies different ideal points with each other. The compact initial physical closure and native trace representation remain explicit. No ledger status change requested; MLC and the general cofinality/whole-impression obligation remain open.

## Attribution

Builds on the archive's November 26 localized-impression decomposition and finite contact theorem, the Kahn–Lyubich direct-decoration framework as analyzed there, and Mathlib. No priority claim about the general topological argument and no human review.
