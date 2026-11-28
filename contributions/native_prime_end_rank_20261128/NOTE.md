---
ledger: DIRECT_DECORATION_END_PRIME_END_COFINALITY
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="native-prime-end-rank-20261128"></a>

# Effective rank of periodic native prime-end footprints

## Claim

For a periodic direct-decoration address, sample cylinders once per return block of length p. Let A_n be the exact exterior angular footprint, D the angular return of f_c^p, and S_j the s disjoint compact nonempty root sectors. Label the actual depth-n sectors by A_n intersect D^{-n}(S_j). If the first-return sectors lie in their parent sectors with parent rule t, the surviving label set at every depth is exactly the image of t^s. Moreover its size is the exact cardinality of the limiting angular footprint, under the native shrinking-sector hypothesis. Two distinct labels in that finite image obstruct ordinary whole-trace cofinality at every center. The test requires only s repetitions of the block, not an unknown finite lookahead.

The theorem derives stationarity from actual physical return and chart identities; it does not postulate a stationary abstract automaton separately.

For arbitrary (not necessarily periodic) addresses, the rank is at most r if and only if for every starting threshold N there is a finite descendant block starting at depth n ≥ N whose ancestor map has image of size at most r. This is a tail criterion, not a root-prefix criterion. At r=1 it gives the exact synchronization criterion for a singleton limiting footprint. Ordinary cofinality further requires that its unique angle be interior to every finite footprint; this is kept as a separate condition.

The arbitrary-address theorem takes all shifted physical cylinder chains Q(a,n), with the actual quadratic return mapping Q(a,n+1) bijectively onto Q(a+1,n). The root-sector label is defined by the angular return to the common root. The first-return geometric sector incidences on shifted addresses force the higher-depth ancestor rules, so the late-block criterion counts actual angles rather than a detached symbolic model.

## Evidence

Candidate Lean source: [NativePrimeEndPeriodicRank.lean](../../formalization/weighted/NativePrimeEndPeriodicRank.lean). Validation pending exact-head CI; no successful kernel check claimed yet.

Additional candidate Lean source: [NativePrimeEndTailRank.lean](../../formalization/weighted/NativePrimeEndTailRank.lean). The forward implication of the tail criterion uses the eventual exact finite census. In the reverse direction choose a separating depth, then a low-rank block starting after that depth. Every live label is in the image of that block, so the actual limiting angles inject into its finite image. This avoids claiming that a single early low-rank prefix suffices.

Proof strategy: the image sets of repeated t form a decreasing finite chain, with equality at any step forcing all subsequent equalities. There can be at most s strict decreases. The exact sector-contact/ancestor identity then identifies every live label set with the stable image. The shrinking mesh supplies separation of the finite limiting angles at some depth, where the existing live-sector bijection identifies the full footprint with the same stable image. For the physical statement, the polynomial exterior image identity and the chart relation force angular bijectivity. The pullback definition of the labels forces exact sector transport, and injectivity propagates the first-return containment to every depth. Thus all counts and obstructions refer to the footprint itself.

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION; PrimeEndSectorRank.lean, PrimeEndSectorFilters.lean, DecorationCriticalCycle.lean, and research/independent_audits/decoration_end_cofinality_20261126/NOTE.md.

## Boundary

The November 26 native counterexample to universal cofinality and the existing existential lookahead theorem are prior work. The new targets are an effective, exact periodic rank law and a necessary-and-sufficient late-block rank law for arbitrary addresses, with the geometric bridge made explicit. This does not construct the Böttcher chart or verify its identities for all physical cylinders, prove the sector mesh for new geometric classes, prove unconditional native geometry for arbitrary addresses, or establish interiority of a singleton limit angle. The theorem has explicit native geometric hypotheses, not a proof of the entire ledger obligation. No ledger status change or MLC claim. Local Lean is unavailable; CI is the validation gate.

## Attribution

Builds on the archive's direct-decoration analysis, Kahn–Lyubich's direct-decoration construction, and the prior formal sector contact and angular transport results. No assertion of priority over the mathematical literature is made.
