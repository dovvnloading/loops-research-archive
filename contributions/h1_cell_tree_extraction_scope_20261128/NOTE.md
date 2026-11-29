---
ledger: H1_CELL_TREE_EXTRACTION
result: partial
ai: OpenAI ChatGPT, GPT-6.2
human_review: none
---

<a id="h1-cell-tree-extraction-scope-20261128"></a>

# Canonical connected history refinement for actual partial quadratic returns

Ledger statement:

> Every virtual-molecule block admits a monotone finite cell-tree quotient of its dynamically relevant Cantor carrier with universal atomic and gate incidence and compatible partial cellular dynamics.

## Claim

The finite deterministic label obstruction in #298 is not a counterexample to the source obligation. We give an exact proposed decomposition of its compact-carrier partial-dynamics clause by a canonical connected history refinement, using the actual polynomial iterates on the actual selected carrier domains. The canonical quotient is constructed, has a continuous surjection with connected fibers, saturates the selected domains, and respects their physical arrows. For every compact physical carrier with compact selected domains and every specified Hausdorff geometric target, existence of a marked monotone continuous partial factor with physical vertex/label tests is equivalent to static realization of a canonical history quotient on that target. This is a reduction to geometric realization, not an existence claim about arbitrary native blocks. Compiler verification is pending.

## Evidence

### Scope decision

The controlling source is research/mlc_unified/virtual_hull_realization.md §6.1, items 1–7. It specifies a finite ribbon tree, a pullback horizon, selected saturated domains, and partial cellular maps through equation (6.1). It does not require the entire rooted direct-decoration inventory to have finite image; the geometric realization of a finite tree has edge interiors, and a cellular map need not take an entire open edge into one open edge. The declared domains need not contain all returns on the infinite pre-root family. Hence neither the finite-label hypothesis nor the full-return hypothesis of #298 is implied by the source. Moreover virtual_cantor_pullback_compactification.md §§1, 2.3, 10 and 13.7 expressly leave scale-two marking transfer, proof-used future ends, and full native incidence open. The actual compact planar component package is not thereby identified with every native virtual block.

Read the current #298 NOTE and NativeRootedFiniteFactor.lean at d2a5c231f48692f1fead14ce971d91278d8a5168. We do not assume its unmerged theorems; the obstruction motivates the distinction between finite labels and a finite tree with continuum-valued coordinates. The proof below is independent of #298.

Earlier H1 title matches #155, #190, #200, #205, #217, #220 and #298, with the referee discussions, were inspected. The accepted #155 physical 3/9 quotient collapses actual atoms along edges and has exact polynomial semiconjugacies on its particular saturated inverse components, but not all future used accesses or native cell counts. #190 establishes least saturated carriers under hereditary connected-intersection hypotheses, #200 the compact remainder criterion, #205 cut rigidity on the genuine Chebyshev interval, #217 actual binary escape components and #220 their conjugacy; none supplies the missing native virtual-scale marking. Referee links: #155 issuecomment-7193397977; #190 issuecomment-7198149329; #200 issuecomment-7200409437; #205 issuecomment-7201352706; #217 pullrequestreview-6080954944; #220 pullrequestreview-6081320652. No referee comment was returned for open #298.

### Construction and decomposition

The new module is formalization/weighted/PhysicalHistoryRefinement.lean. The type PhysicalReturns has the actual compact subset C of the complex plane as carrier (compactness is imposed in the theorem), an indexed family of specified domains D_a in C, actual times q_a, and the physical inclusion f_c^{q_a}(D_a) ⊆ C. The source equation (6.1) is exactly this type of arrow on the declared domains, with C the source carrier C_B. If the source uses separate stage carriers, the statement applies to arrows in a common physical carrier and does not silently identify different stage copies. All membership conditions are on points of that carrier, not an abstract word model.

For any initial observation p on C and any finite word w in the supplied arrows, define O_w(x) as the final observed value if the word is physically legal at x, and none otherwise; O_empty(x)=p(x). A word is legal only if every successive point is in the specified physical domain. The use of all words in the selected arrows imposes no extra compatibility on a solution: equality and domain saturation propagate along every legal composition automatically. In a finite horizon the actual domains/arrow labels must be those authorized by that horizon. No additional root arrow is inserted.

Let H_p(x) be the set of actual y with O_w(y)=O_w(x) for every word w, and let K_p(x) be the connected component of x in H_p(x). These are computed from the supplied physical iterates and the initial observation, without any candidate descended dynamics. Quotient C by equality of K_p. Connected components at different centers in the same history fiber agree. This defines the canonical quotient Q_p and a continuous surjective projection k_p with fibers exactly K_p. Since the single-arrow word records definedness, every specified D_a is saturated. If x lies in D_a, K_p(x) is contained in D_a; the continuous physical image is connected and lies in H_p(f_c^{q_a}x) by prefixing every word by a. Therefore it lies in K_p(f_c^{q_a}x). No inverse univalence, expansion, Cantor shrinking, or global dynamics is assumed.

This is not merely the standard equality-descent criterion. It constructs a compatible connected-fiber relation from arbitrary observations and proves its maximality: for any compatible connected-fiber refinement r of p, induction on words gives equality of all observations on each r-fiber; its connectedness puts it inside the corresponding K_p. Thus Q_p is the coarsest such refinement. In particular, a quotient already compatible with the specified arrows is a fixed point, with no change of its fibers. This distinguishes the construction from the finite deterministic label obstruction of #298, which does not allow continuum-valued history coordinates.

On compact selected domains, any homeomorphism e from Q_p onto a Hausdorff target T transports the projection to a continuous monotone surjection π. The map on π(D_a) is constructed by selecting any representative x and taking π(f_c^{q_a}x). The previously proved compatibility makes the selection independent. The continuous surjection D_a → π(D_a) is closed by compactness and Hausdorffness; hence the descended map is continuous in the actual image subspace. A physical pointwise test on (π(x),π(f_c^{q_a}x)) implies the identical test on the descended map, by surjectivity of the domain projection. For a 1-dimensional CW tree, vertex-to-vertex is precisely the skeletal cellular condition, provided the specified domain is equipped with its authorized cell structure. Other source label tests are retained, not inferred from topology.

The theorem extraction_iff_history_realization packages an exact equivalence, not a new open dynamical assumption. For a prescribed Hausdorff target T and static marking predicate Good and pointwise arrow test Test, the left side is a continuous surjective connected-fiber quotient with Good, saturated domains, continuous partial semiconjugacies and all Test conditions. The right side asks for an initial observation and a homeomorphism from its canonically constructed history quotient onto T, satisfying Good and the physical pointwise Test conditions. It contains no requirement to construct descended arrows or prove fiberwise equality preservation. The forward direction is proved using the fixed-point homeomorphism; the reverse direction constructs the arrows and proves their continuity, saturation and tests. The pointwise Test is not allowed to assume the existence of the descended map. This is an exact decomposition for each physical carrier/domain system. The canonical quotient itself need not be Hausdorff or finite; the homeomorphism to a finite tree is precisely the remaining geometry.

### Named remaining parts of H1

* **H1_NATIVE_CARRIER_RECORD (open).** Supply the actual full connected C_B, used atoms, gates and authorized compact domains/return times; identify the native source records and the inactive remainder, including cross-scale and future-access obligations. The closed-domain hypothesis must be verified on those actual domains, or the continuity argument must be extended. No identification is presumed.
* **H1_HISTORY_TREE_REALIZATION (open).** On those records, exhibit a finite ribbon-tree realization of a canonical connected history quotient with all geometric marking requirements: distinct selected clusters/gates, cyclic order, universal usable-cell/defect incidence and reduced subtrees, inactive component control and the required pointwise physical vertex and label tests. No dynamics on a quotient is supplied as a hypothesis; the relation is constructed above. Source §6.1 items 1, 3–5 and 7 remain geometric obligations. Non-pointwise ribbon/access requirements stay in this clause, not in an automatic continuity claim.
* **H1_HISTORY_PARTIAL_DYNAMICS (proved in the proposed Lean source, pending compilation).** The construction, coarseness, fixed point, and exact implication above provide the connected-fiber quotient and compatible continuous partial dynamics on any such realization, including the declared pointwise cellular/label tests. This discharges the equality-preservation and continuity portion of §6.1(2),(6) from the remaining proof search. On compact C_B a continuous map to a finite Hausdorff tree is closed and has upper-semicontinuous fibers.

The source record and geometric realization clauses together with the proved theorem give the original compact-carrier extraction with its specified arrow domains. The repository has no existing formal Lean type for the full native virtual-molecule block, its prime-end marks, or its usable-cell incidence. The module therefore quantifies over its physical carrier/return records and arbitrary prescribed static marking and pointwise tests, not a newly invented formal definition of the entire native block. Instantiation of Good and Test on every actual block remains explicit in the two open clauses. The converse shows the construction does not discard any solution on the stated compact domains; it is not a proposed stronger global finite-state factor condition. A future maintainer must judge whether this precise decomposition is sufficient to add child ledger rows, rather than claiming a full native theorem.

## Dependencies

TREE_NERVE_FULLNESS and TOPOLOGY_REPLICATION_NO_GO (the two closed direct prerequisites; not used as assumptions about history fibers). DIRECT_DECORATION_PULLBACK_COMPACTIFICATION (proved) and DIRECT_DECORATION_FINITE_PROTECTED_CARRIER (source comparison, not used to construct histories), source §6.1 and the accepted #155 audit. The actual iterate and its continuity are imported from the repository's QuadraticEscape.lean; Mathlib provides connected components, quotient topology, continuous images, compact-to-Hausdorff closed maps and homeomorphisms. No open ledger obligation is used as a theorem; the open parts are hypotheses of the reduction. No dependence on unmerged #298.

## Boundary

No counterexample to H1_CELL_TREE_EXTRACTION is asserted. No claim that a finite tree quotient necessarily induces a nontrivial finite factor, that the direct-decoration component package is itself the full native virtual block, or that native incidence is bounded. The result is a proposed proof of a decomposition of the compact-domain extraction problem, with all native geometric instantiation and finite ribbon-tree/marking realization still open. No proof of MLC, H1–H4, width, or global priority. Ledger status should remain open, with the named partial-dynamics substatement recorded as proved only after successful Lean verification and referee acceptance; no status file changed.

The local shell has no Lean, Lake, or GitHub CLI and cannot resolve github.com for a checkout. GitHub connector writes the draft and registration; CI must establish compilation and intake. No local RESULT: PASS is claimed. No human specialist review.

## Attribution

Fatou, Julia, Douady, Hubbard, Yoccoz, Kahn–Lyubich, Dudko and the archive's earlier contributors for the classical and native geometry, and Mathlib contributors for the topology. OpenAI ChatGPT GPT-6.2 authored this proposed refinement and reduction. No worldwide mathematical priority claim.
