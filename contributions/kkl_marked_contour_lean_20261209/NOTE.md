---
ledger: KKL_BOUNDED_VISITS_INTERVAL_GROWTH_REPAIR
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="kkl-marked-contour-lean-20261209"></a>

# Kernel-oriented formalization of finite marked-contour growth

## Claim

For finite cyclic marked-contour states, the exact number of proper length-k starts meeting a fixed length-r run is min(M,r+k-1), for positive M,k,r with k,r at most M. This includes punctured circles (length M), whose starting atom records the omitted endpoint. Consequently strict pigeonhole excess yields a repeated start. Under backwards properness, a nonnegative expanding edge mass and eventual escape from every proper zero-mass state, proper periodic states are impossible. With nondecreasing lengths and endpoint-aware identification by start and length, more than r+k-1 distinct critical encounters force growth or full saturation. The variable-time enlargement chain has at most the cumulative candidate count, hence at most (12b-1)^2 states when r=6b and K=12b-1 (a shorter limb can be enlarged to the bound).

## Evidence

Lean source: [KKLMarkedContourGrowth.lean](../../formalization/weighted/KKLMarkedContourGrowth.lean). It formalizes the finite combinatorial conclusions of the earlier [November 6 audit](../../research/independent_audits/interval_growth_repair_20261106.md), rather than asserting the native geometric bridge.

1. A shared atom has coordinates i<k and j<r with s+i=j in ZMod M. Translate by k-1; the resulting residue is t=j+k-1-i, in the range [0,r+k-1). Conversely split at t=k-1 to recover a shared atom. Reducing t modulo M does not change the candidate start. On the first min(M,r+k-1) integers the residue map is injective, giving the exact cardinality. The strict excess result applies to the indexed visit list rather than substituting encounter positions for actual times.
2. If a positive-weight proper state has period q>0, its weight strictly increases along that period, a contradiction. If a periodic state has zero weight, choose an escape time n. A multiple (n+1)q of the period lies beyond n and returns to the state. Backwards properness rules out saturation at n; nondecreasing weight on the segment from n to the period multiple rules out positive mass at n. Thus neither escape alternative is compatible with periodicity. This proof does not assume that the zero-mass escape time is uniformly bounded.
3. Properness of the final image implies properness of all prefixes. If final length has not grown, every intermediate length equals the initial one. Strict excess produces equal starts at distinct actual encounter times. Endpoint-aware identification then produces equal states, contradicting proper nonperiodicity.
4. For a chain of positive-time images followed by enlargement, assume nondecreasing lengths and equality of each enlargement at equal length. Any repeat would lie on a constant-length plateau; the step equalities compose to a positive iterate returning to the repeated state. The map to (length,start) is therefore injective. The finite union over lengths 1,...,K has cardinality at most slotCount(r,K), the sum of r+k-1 over those lengths. The algebraic identity 2 slotCount(r,K)+K=K(2r+K) yields the square bound and the strict 216b² comparison.

5. The endpoint-aware proper-run type proves containment rigidity, including distinct length-M punctures. The arithmetic gate-count lemma finds a birth candidate at the critical degree-two step or a noncritical increase from one gate to two. If a proper zero-weight orbit advances cyclically and a specified phase certifies birth, its zero-weight proper segment ends within one cycle: choose the residue of the difference between the birth phase and the initial phase, then take the next step. Combining this with expanding mass gives nonperiodicity without assuming eventual escape separately. Identification of the candidate gate event with actual edge birth is still geometric input.

6. **Complete-word certificate (new extension).** Under nonempty ordered atom substitutions, iterates preserve concatenation and cannot decrease word length. If a nonempty word returns after q steps, its first atom must have a one-letter q-step image (otherwise the remaining letters cannot shrink enough to compensate); equality of the word then forces the first atom itself to return. Thus excluding singleton periodicity excludes all proper word periodicity. For a finite alphabet of m atoms, absence of singleton cycles is equivalent to every singleton having image length at least two at time m: if it stays a singleton through m steps, m+1 letters lie in an m-element alphabet, and a repeated letter gives a positive period. Conversely, a singleton cycle returns at arbitrarily large multiples of its period and contradicts growth. This is a finite test, not a spectral-radius assertion.
7. **Quantitative strengthening.** If the finite certificate succeeds, every word of length k grows to length at least 2^q k after qm iterations, by additivity of ordered substitution and induction. A proper contour orbit with the complete ordered-word trace identity and maximal proper length M must saturate whenever 2^q k>M. This includes the punctured-circle length M as proper. The result gives a new model-level saturation criterion independent of a separately chosen edge-weight vector. It is conditional on complete occurrence-preserving substitution and is not claimed for arbitrary selected or compressed native contours.
8. The proper-run containment theorem now derives monotonicity and plateau equality from one-step length nondecrease, actual positive-time proper-image containment, and injective marked run identification, rather than requiring plateau equality as an independent premise.

9. **Endpoint-birth tolerant strengthening.** An exact word identity is unnecessary and may be too restrictive when an internal marked endpoint births additional atoms. Replace it by the ordered sublist relation between the mandatory substituted word and the actual complete proper trace. Substitution preserves ordered sublists, so the entire mandatory iterated word embeds in the actual trace at every proper time. Its length is a lower bound even in the presence of additional births. If each atom doubles within L iterations, the contour saturates whenever 2^q k>M after qL steps. Proper periodicity is likewise impossible, since a multiple of a period is also a multiple of L and the positive trace cannot be both repeated and strictly longer. The bound permits an instance-specific L smaller than the alphabet cardinality. For the audit's ten-atom positive substitution, independent exact enumeration gives L=3; its three-atom negative control retains the fixed atom 0. These checks concern the abstract examples only. The sublist hypothesis retains multiplicity and order, and is strictly weaker than equality; it does not assert that the native pullback actually has this property.

10. **Multiplicity-only bridge.** The preceding ordered-sublist requirement is stronger than the numerical conclusions need. A sub-permutation (an ordered sublist after a permutation) is exactly a per-label occurrence-count inequality. If the required physical occurrence tags are pairwise distinct and all appear in the actual target trace, mapping those tags to marking labels gives the sub-permutation even when different sheets share a label. Substitution preserves sub-permutations; consequently the prior doubling, saturation and nonperiodicity theorems survive without proving global order compatibility. One may not replace multiplicity by ordinary set containment on marking labels.
11. **Rank certificate and context dependence.** A branching-time certificate at time L supplies the rank of an atom as its first branching time, at most L. Any singleton transition decreases that rank; conversely a nonempty substitution with rank at most R doubles every singleton within R+1 steps. More generally, different proper states may admit different local image blocks. For each individual source occurrence, require either two distinct target occurrences, or one child with strictly smaller rank, using a common rank bounded by R. All child blocks must be charged jointly, not independently reusing target occurrences; their flattened list is a sub-permutation of the actual target trace. Give an atom weight R+1+(R-rank(a)), between R+1 and 2R+1. Two children carry weight at least 2R+2; a unary child gains at least one because its rank decreases. Summing over all source occurrences proves that the target mass is at least the source mass plus the number of source occurrences. The proof does not require a fixed image word, a global cyclic-order identification, or a spectral radius estimate on whole intervals. Proper periodicity is impossible. For proper traces of length at most M, saturation occurs as soon as the initial rank mass plus the number of steps exceeds (2R+1)M.
12. **Native acceptance interface.** The new tagged-block theorem reduces global multiplicity domination to two explicit requirements: local blocks with the rank-or-branching property, and one distinct tag for every required target occurrence belonging to the actual complete target trace. Distinct labels are not required. On a proper image, a chart with no wrapping can potentially furnish these tags; the isolated-star/regular-edge chart results in the [native localization audit](../../research/independent_audits/kkl_native_vertex_preimage_gate_localization_20261106.md) explain where such charts are available and where they are not. We do not infer the tagged occurrence match from an abstract edge incidence or from the number of local sectors alone. The native non-LC small-Julia gate atlas, complete marking identification and rank-or-branching proof are still the geometric obligations. The final chained theorem combines the local rank certificate with actual run identification, shortness and containment and derives the visit bound without separately assuming interval nonperiodicity or one-step length growth.

13. **Deriving the local rank from the edge/vertex mechanism.** Let A be the finite alphabet and p the vertex phase period. For an edge atom take its rank to be the number of alphabet atoms with strictly larger real score. For a vertex atom take the rank to be |A|+1 plus the modular distance to the designated birth phase. Both ranks are bounded by |A|+p. A unary edge-to-edge transition that strictly increases score decreases the first rank; a unary vertex-to-edge transition decreases the rank by its range; a unary vertex-to-vertex transition advances one phase and must start away from the birth event, so decreases its distance. A unary edge-to-vertex transition is forbidden. These are conditions only on the possible unary transitions: every block of length at least two needs no score inequality or rank constraint on its children. They recover a common rank for the context-dependent local theorem, without imposing a globally fixed substitution. In a geometric application the increasing edge score and compulsory birth phase still need proof on actual singleton transitions.
14. **Sharp context-dependent doubling deadline.** At a remaining horizon d assign an atom weight two when its rank is less than d and one otherwise. The child block's deadline mass at d is at least the parent's weight at d+1: a block with at least two children supplies two units, and a unary child with decreasing rank inherits the deadline whenever it is required. Sub-permutation domination preserves this sum. Iterating the inequality backward from the final horizon yields length at least twice the initial length after R+1 proper steps, since the deadline mass is twice length at d=R+1 and ordinary length at d=0. Thus after q(R+1) proper steps the length is at least 2^q times the initial length, even with context-dependent block choices and extra births. In particular the edge/vertex rank construction gives saturation whenever 2^q times the initial length exceeds the maximal proper length, by time q(|A|+p+1). No distinct genealogical descendants are implicitly reused: the simultaneous sub-permutation premise is essential.
15. Exact independent finite regression in this session tested 5,649 admissible local ranked blocks, 31,653 deadline-potential inequalities, and 113,588 two-occurrence examples with extra births and reordered outputs, using ranks 0..R for R=0..4. All passed. A unary image of a single label may be either of two disjoint singleton targets of smaller rank; no nonempty fixed mandatory image word is a sub-permutation of both. This is why the context-dependent extension is strictly more flexible than assuming a fixed word; it is an abstract witness, not an actual KKL configuration.

The registered declarations are:
- meets_mem_starts
- mem_starts_meets
- starts_card_le
- starts_card_exact
- strict_excess_repeats
- orbit_add
- orbit_proper_backward
- orbit_proper_prefix
- orbit_mass_mono
- orbit_mass_strict
- period_multiple
- no_proper_period
- no_repeat_before
- orbit_length_mono
- critical_visits_force_growth
- mem_shortStates
- shortStates_card_le
- slotCount_twice
- kkl_slotCount
- plateau_orbit
- critical_chain_bound
- kkl_published_bound_exceeds_slots
- properRun_eq
- contained_length
- contained_same_length
- distinct_punctures_not_contained
- gate_birth_event
- zero_escape_from_phase_event
- no_period_with_gate_event
- wordStep_append
- wordOrbit_append
- wordOrbit_cons
- wordStep_length_ge
- wordOrbit_length_ge
- singleton_of_length_one
- periodic_word_forces_singleton
- singleton_growth_by_card
- singleton_cycle_free_iff_card_growth
- wordOrbit_length_mul
- wordOrbit_length_doubling
- proper_trace_orbit
- no_period_from_word_certificate
- saturation_from_word_certificate
- properRun_chain_bound
- wordStep_sublist
- proper_trace_sublist_orbit
- proper_trace_length_nondecrease
- saturation_from_subword_certificate
- no_period_from_subword_certificate
- subperm_length_bound
- wordStep_subperm
- occurrence_domination_iff_counts
- tagged_occurrences_subperm
- proper_trace_subperm_orbit
- saturation_from_multiplicity_certificate
- no_period_from_multiplicity_certificate
- exists_rank_from_growth
- singleton_growth_from_rank
- rankMass_bounds
- rankMass_append
- rankMass_subperm
- ranked_block_gain
- ranked_blocks_gain
- ranked_blocks_target_gain
- ranked_blocks_length_ge
- ranked_transition_length_ge
- ranked_transition_from_tags
- ranked_transition_gain
- ranked_orbit_gain
- no_period_from_ranked_transitions
- saturation_from_ranked_transitions
- ranked_properRun_chain_bound
- higherScoreRank_le_card
- higherScoreRank_strict
- phase_distance_decreases
- edge_vertex_unary_rank
- unary_blocks_ranked
- deadlineMass_append
- deadlineMass_subperm
- deadlineMass_ge_length
- deadlineMass_zero
- deadlineMass_full
- deadline_block_gain
- deadline_blocks_gain
- deadline_transition_gain
- deadline_orbit_gain
- ranked_length_doubles
- ranked_length_doubles_iterated
- ranked_exponential_saturation
- edge_vertex_exponential_saturation

The argument is all-parameter, not an enumeration. Lean 4.32 and Mathlib are not installed in this execution environment, and outbound git access is unavailable. The earlier 49-declaration commit 05e753ed625c175f0626ae8b0c8040376ef60ad2 passed all 24 workflow runs, including the Mathlib build and transitive axiom audit ([run 48524726886](https://github.com/dovvnloading/loops-research-archive/actions/runs/48524726886)). The extension in Sections 10–15 is submitted to the same CI; no local kernel pass is asserted.

## Dependencies

Ledger: KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST (source audit prerequisite). Finite mathematical dependencies: the explicitly stated marked-contour model assumptions in the November 6 audit, Sections 4–7; Mathlib finite sets, cyclic residues, real order and arithmetic. In particular expansion, backwards properness, zero-mass escape, endpoint-faithful state identification and plateau step equality remain explicit hypotheses where used.

## Boundary

This is a formalization of the finite repair and its logical interface, not a construction of actual native KKL prime-end attachment gates, edge traversal multiplicities, or saturated contour lifts. The finite arithmetic and phase-clock parts of the zero-weight escape mechanism are formalized. Its geometric attachment/preimage-to-edge birth implication and realization on the non-locally-connected physical boundary remain to be connected to the Lean hypotheses. No native wave crest or source theorem is promoted; no ledger status changes are proposed. The source bound is conditional on this remaining identification. In the complete-word alternative the native boundary must furnish nonempty ordered atom images, one-step compatibility of the entire proper trace (with all multiplicities), or the weaker ordered-sublist embedding that tolerates extra births, and a finite cardinality-time growth certificate. The subsequent multiplicity and rank results further weaken these premises to distinct occurrence tags, a common bounded rank and locally chosen child blocks. This narrows the native task but does not construct the missing physical occurrences, nor establish the edge-score and vertex-phase unary conditions for every native state. The mathematical advance is the finite growth and stopping theorem with weaker hypotheses, not a claim that actual KKL geometry already provides them. No claim about H1–H4, UPTCR or MLC is made.

## Attribution

Kahn, Kapiamba and Lyubich, *MLC for parabolically bounded primitive renormalization*, arXiv:2606.27272v1, Proposition 6.9 and Lemma 6.4; the archive's November 6 marked-contour audit and Section 3.2 of direct_decoration_wave_proof_use_ledger.md. The present contribution is Lean formalization of the finite results and the explicit periodic-orbit/plateau argument. No priority beyond the archive is asserted.
