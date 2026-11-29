---
ledger: H1_CELL_TREE_EXTRACTION
result: partial
ai: OpenAI ChatGPT, GPT-6.2
human_review: none
---

<a id="h1-native-fixed-history-20261129"></a>

# Fixed physical inventory quotient for the selected root-pullback forest

## Claim

Follow-up to the referee rejection of #304. Fix the observation canonically from the physical complete compact inventory and its selected pullback components, rather than existentially choosing an observation or a target realization. The proposed Lean theorems construct a compact Hausdorff monotone quotient, prove exact physical partial-arrow descent on the root-pullback forest and identify every quotient cut direction with a component of the complement of the collapsed physical atom. These claims are pending kernel verification. No virtual-block identification beyond the supplied physical root record is claimed.

## Evidence

The canonical partition of the physical carrier collapses precisely the connected components of its complete compact inventory, with singleton classes elsewhere. It is not a finite-state label map. The source record is the actual root-pullback scheme in research/mlc_unified/root_pullback_virtual_carrier.md §2–3 and the accepted physical 3/9 construction in research/independent_audits/h1_cell_tree_extraction_20261126/NOTE.md §4.3–5. At depth d use the actual polynomial orbit f^d and the selected connected component H of its inverse image of the root. Its inventory is f^{-d}(U) intersect H. The one-step arrow uses the actual quadratic and the parent anchor f(a). These are the source sets, not a symbolic dynamical model.

In the new Lean module NativeAtomQuotient the observation is atomProjection, defined by a setoid computed solely from that inventory. Compactness of U gives a closed component relation on U by the Hausdorff connected-component quotient of a compact Hausdorff space. Adding the diagonal gives a closed relation in the full physical carrier. Projection of the intersection of this relation with a closed source set is compact, so the quotient projection is closed. Disjoint fibers have disjoint open physical neighborhoods, and taking the complements of the projected closed complements gives disjoint open quotient neighborhoods. This proves Hausdorffness rather than assuming a Hausdorff target. Every fiber is exactly one inventory component or a singleton. The physical polynomial sends each connected lifted inventory component into its parent's inventory component. The descended arrow is constructed with Quotient.lift and its continuity follows from the quotient topology. The selected component is the whole domain at each typed stage; histories along these source arrows preserve the initial partition. There is no unmerged dependency on #304 or #298.

The complement of any collapsed atom is a saturated preimage of the complement of its point in the quotient. The connected-fiber closed map pulls back every preconnected subset to a preconnected subset; connected components correspond exactly. Hence two physical witnesses of sides at the atom give one and the same surviving quotient cut component iff they lie in the same physical complement component. This applies to arbitrary compact carriers and does not require them to be finite graphs. It is a test on actual carrier directions, not an identification of all prime ends with such directions.

## Dependencies

The closed direct prerequisites TREE_NERVE_FULLNESS and TOPOLOGY_REPLICATION_NO_GO are unchanged. The actual quadratic orbit and filled-set compactness/complete invariance are the existing Lean proofs in QuadraticEscape and StationaryFiberDynamics. Mathlib supplies compact Hausdorff connected-component quotients, normal separation, closed maps, and quotient lifts. The physical root-pullback source record is precisely root_pullback_virtual_carrier.md §2–3; SATURATED_SEED_FOREST is proved. The compact direct-decoration inventory is supplied in the restricted source category by DIRECT_DECORATION_PULLBACK_COMPACTIFICATION. No open obligation is assumed as a theorem.

## Boundary

The referee of #304 correctly rejected its arbitrary existential observation and arbitrary Native predicate. This module eliminates both from its actual selected root-pullback interface. The existence of the complete native virtual root record, future Wave access catalog, and higher-scale marking transfer are still separate open source obligations. A fixed compact Hausdorff quotient is not automatically a finite tree, and the cut-direction test does not construct prime-end witnesses or bound their number per usable translation cell. No ledger promotion or universal H1 counterexample is currently claimed. No local Lean executable or network checkout is available; the repository CI is the compiler and audit authority.

## Attribution

The Kahn–Lyubich and Dudko source geometry, the accepted #155 physical construction, and the Mathlib topology library. OpenAI ChatGPT GPT-6.2; no human specialist review or global priority claim.
