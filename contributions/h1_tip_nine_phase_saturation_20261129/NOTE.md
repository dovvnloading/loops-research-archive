---
ledger: H1_CELL_TREE_EXTRACTION
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h1-tip-nine-phase-saturation-20261129"></a>

# Nine-phase physical saturation at the 3/9 tip

## Claim

Construct the actual real Cantor packet of the accepted 3/9 direct-decoration stage by polynomial preimage recursion. Prove the least compact forward-invariant saturation, retaining both six-step inverse branches and nine-step primitive return. The exact real-spine trace is unchanged, all nine physical terminal phase packets are distinct exact connected components of the saturated compactum, and the fixed component-collapse quotient on the enlarged real hull is an interval path with a forward-closed finite physical marking of at most 23 vertices and continuous cellular dynamics at every iterate including time nine. This is a source-specific physical construction; no native virtual-block data are assumed or claimed.

## Evidence

The accepted #155 audit §§4–6 constructs the actual polynomial, real spine, terminal interval, binary pre-root shift with time six, and separately typed primitive orbit of time nine. Here the exact parameter is constructed using the existing real root-certificate theorem on the identical dyadic isolating interval. The dividing fixed point is likewise constructed by IVT in the accepted bracket. The real branch is uniquely identified by strict monotonicity of G=f³ on [0,1/5] and its second iterate on [0,a]. The complete compact atom set is constructed as the intersection of the closed recursive approximants A_0=I and A_(n+1)=K9 union (I intersect (f^6)^(-1)(A_n)); this matches the actual two source inverse cylinders by the uniqueness of positive/negative real preimages. In particular f^6(U)=U union f^6(K9). We prove f^9(K9)=K9 by signed real interval monotonicity and the exact endpoint identities. Hence f^9(U)=f^3(U) union K9. This is not the old pre-root shift retimed to nine.

The finite forward saturation S is the union of all f^j(U), 0<=j<9. It is compact, f(S)=S, and least among forward-invariant sets containing U. The least connected real hull is [c,f(c)], which is forward invariant, lies in the actual filled Julia set and, using the accepted empty-interior source theorem, is full in the actual Julia set. Lean file: formalization/weighted/TipNinePhaseSaturation.lean. The new kernel development is independent of the unmerged #307 and #315.

### Positive phase saturation and fixed extraction

The source clock-six inverse cylinders cannot be replaced by clock-nine ones: the exact image identities are R6(U)=U∪D6 and R9(U)=R3(U)∪K9. The union of the first nine images is therefore forward invariant and onto under f. Its intersection with the original I is exactly U: the 1,2,4,5 images miss I by interval enclosures, the G=f^3 image meets I only at the common endpoint a, and the 6,7,8 images reduce to the first three images plus the separate terminal phases D6,D7,D8. Those phases miss I. No original atom components in I merge with one another on passing to S. The explicit two gaps ±1/32 bound the central packet and are absent from S. In fact S∩[-1/32,1/32]=K9, using the exact monotone G² return and R6(1/32)<-1/10. This proves that K9 is an entire connected component of S, not just a declared label.

For D_j=f^j(K9), j=1,...,8, the exact component statement follows by backward induction from D9=K9. Each connected component of S containing the phase anchor maps inside the successor phase component. A real noncritical predecessor packet D_j is disjoint from zero, and maps onto the next packet. A connected extension of D_j mapping into the next packet cannot cross zero, since the next packet omits c=f(0) (the image of a set disjoint from 0). On the same real half-line f is injective, so no such extension is possible. Thus all phase packets are exact components. They are distinct: applying the appropriate number of remaining iterates to any claimed equal pair of components would identify the terminal packet with a noncentral phase disjoint from I. This argument also proves absence of extra absorption into the nine terminal packets under the fixed saturation.

The observation q is the integral of the distance to the actual compact S, starting at c. Its equality relation is precisely equality or containment of the intervening interval in S. Consequently its fibers are the actual ambient connected components and singleton gap points. It maps the enlarged real hull continuously and monotonically onto a nondegenerate closed interval and is upper semicontinuous. Its exact trace on I has the original component equivalence. The actual polynomial descends through q: it sends every connected interval contained in S into a connected subset of S. The quotient map is closed by compactness, so the descended map is continuous. All iterate semiconjugacies follow, in particular the ninth iterate. The complete finite physical marking used here consists of the critical orbit entries through time 18 and the three entries of the actual dividing point orbit plus the negative dividing endpoint. These are forward closed by the exact tip equation and fixed point relation; there are at most 23 physical points and hence at most 23 marked vertices. Every endpoint of the quotient interval is marked. Consecutive ordered marks define the closed edges; the cover and disjoint-interior lemmas give the actual finite path subdivision. All its marked vertices map to marked vertices, so each physical iterate descends cellularly. The entire path is its minimal spanning subtree and there is no unmarked branch. This is a bound for this actual physical source marking, not an identification of the original usable translation-cell count.

The actual_tip_nine_phase_path theorem assembles the explicit nonvacuous physical witness on the unique exact parameter and the constructed dividing point. It does not take a RootBlockInput or a candidate tree as a premise. The empty interior of the actual filled Julia set is still the accepted written source analytic input, not a new Lean postcritical-classification theorem.

### Gates and native scope

The source's six intrinsic physical crosscuts are retained as six records, not replaced by a chosen four-element list. The same-side accesses at the two endpoints of K9 still have equal fixed quotient signatures: both land in one exact atom, so in the real path there are only two distinct incident sectors at that collapsed point. The original_gate_list_not_injective theorem verifies this explicitly even after the nine-phase enlargement. The physical source has not proved that this intrinsic six-record list is the complete native Wave list; the larger real hull also changes the complement near the original endpoint crosscuts. No claim of analytic access transport to the enlarged hull is made. The accepted #155 §4.2 already points to the correct possible escape from a purely real approach: the central ninth-iterate pullback has nonreal arms. A complex, source-authorized enlargement retaining the entire native marking could remove the specific real-path obstruction, but its actual gate and original-cell certificate is not supplied here.

## Dependencies

Accepted #155, research/independent_audits/h1_cell_tree_extraction_20261126/NOTE.md §§4–6; DIRECT_DECORATION_PULLBACK_COMPACTIFICATION (proved), FIRST_DECORATION_SCALE_ESCAPE_ATLAS (proved), KL_DECORATION_ESCAPE_PUZZLE (imported), PERIODICALLY_REPELLING_FILLED_JULIA_EMPTY_INTERIOR (imported), and the existing kernel-verified real root and enclosure theorems in DepthThreeReal and the actual quadratic escape/fullness theorems in QuadraticEscapeFullness. No open obligation is a premise. CI is the compiler authority; no local Lean installation.

## Boundary

The original native virtual-Molecule usable-cell and complete proof-use catalogue is not identified in #155. Dudko's survey §4.5 distinguishes the intermediate virtual scales from the final direct-decoration stage. Changing the clock does not provide a witness of native virtual-block membership. The precise partial result is the actual nine-phase physical saturation and finite cellular path, not a nonempty class of actual native virtual blocks. The enlarged real path does not realize the whole six-access source marking injectively, and native membership and full future-use marking are still unproved. Propose the auxiliary theorem H1_TIP_NINE_PHASE_PHYSICAL_PATH only with that explicit scope, conditional on review and successful checks. H1_CELL_TREE_EXTRACTION remains open; no complementary native quantifier reduction is warranted. No ledger files changed.

## Attribution

The accepted #155 and earlier physical tip/source proofs, Kahn–Lyubich, Dudko, Mathlib and the archive's real arithmetic engine. No new human review.
