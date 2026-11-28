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

The periodic classification is stronger than a cardinality equality: the stable root labels are in bijection with the individual limiting angles, each angle in its own root sector, and the parent map is conjugate to inverse angular return. In addition the periodic whole-trace cofinality decision uses only the stable rank-one test and interiority of the unique angle at the first-return footprint. The previously infinite family of interiority tests reduces to that one test because A_(n+1) = A_1 intersect D^{-1}(A_n), and the rank-one limiting angle is fixed by D. These results retain endpoint failure rather than treating endpoints as ordinary interior points.

The last step removes even the infinite-footprint membership test for the periodic case. In the multiplicative unit-circle coordinate zeta, the first-return angular map satisfies zeta(D theta) = zeta(theta)^(2^p). A fixed angle belongs to the infinite footprint exactly when it belongs to the first-return footprint. Consequently ordinary cofinality is equivalent to the stable image of t^s having at most one element and the first-return footprint containing in its interior a root of z^(2^p-1)=1 (p>0 for the native return). This is a finite decision criterion using only the first-return angular geometry and s finite parent transitions; it does not presume endpoint interiority at any later level. The parent transition is itself unique whenever the actual first-return sectors are connected, since the root sectors form a finite disjoint compact cover.

## Evidence

Candidate Lean source: [NativePrimeEndPeriodicRank.lean](../../formalization/weighted/NativePrimeEndPeriodicRank.lean). Validation pending exact-head CI; no successful kernel check claimed yet.

Additional candidate Lean source: [NativePrimeEndTailRank.lean](../../formalization/weighted/NativePrimeEndTailRank.lean). The forward implication of the tail criterion uses the eventual exact finite census. In the reverse direction choose a separating depth, then a low-rank block starting after that depth. Every live label is in the image of that block, so the actual limiting angles inject into its finite image. This avoids claiming that a single early low-rank prefix suffices.

The finite root-of-unity criterion follows by cancellation of the nonzero unit-circle coordinate and the exact first-return preimage recursion. The unique parent function is recovered by connectedness of actual pulled sectors inside the finite disjoint compact root cover; no abstract choice of a transition can change the result.

The root-sector conjugacy follows by selecting one actual angle in every live root sector and using disjointness to obtain an injection; equality of finite ranks makes this injection onto. Exact angular surjectivity lifts each root angle to its child sector, whose parent is t, proving the claimed conjugacy. The return-preimage identity follows from angular injectivity on A_1. For a fixed angle, openness of the intersection of the first-return interior and the preimage of the depth-n interior proves the endpoint test by induction.

Proof strategy: the image sets of repeated t form a decreasing finite chain, with equality at any step forcing all subsequent equalities. There can be at most s strict decreases. The exact sector-contact/ancestor identity then identifies every live label set with the stable image. The shrinking mesh supplies separation of the finite limiting angles at some depth, where the existing live-sector bijection identifies the full footprint with the same stable image. For the physical statement, the polynomial exterior image identity and the chart relation force angular bijectivity. The pullback definition of the labels forces exact sector transport, and injectivity propagates the first-return containment to every depth. Thus all counts and obstructions refer to the footprint itself.

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION; PrimeEndSectorRank.lean, PrimeEndSectorFilters.lean, DecorationCriticalCycle.lean, and research/independent_audits/decoration_end_cofinality_20261126/NOTE.md.

## Boundary

The November 26 native counterexample to universal cofinality and the existing existential lookahead theorem are prior work. The new targets are an effective, exact periodic rank law and a necessary-and-sufficient late-block rank law for arbitrary addresses, with the geometric bridge made explicit. This does not construct the Böttcher chart or verify its identities for all physical cylinders, prove the sector mesh for new geometric classes, prove unconditional native geometry for arbitrary addresses, or evaluate the first-return root-of-unity test for every individual native periodic word. The theorem has explicit native geometric hypotheses, not a proof of the entire ledger obligation. No ledger status change or MLC claim. Local Lean is unavailable; CI is the validation gate.

## Attribution

Builds on the archive's direct-decoration analysis, Kahn–Lyubich's direct-decoration construction, and the prior formal sector contact and angular transport results. No assertion of priority over the mathematical literature is made.
