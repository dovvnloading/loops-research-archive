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

The argument is all-parameter, not an enumeration. Lean 4.32 and Mathlib are not installed in this execution environment, and outbound git access is unavailable. The registered module is submitted for compilation and the repository's transitive proof audit; no local kernel or full contribution-check pass is asserted.

## Dependencies

Ledger: KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST (source audit prerequisite). Finite mathematical dependencies: the explicitly stated marked-contour model assumptions in the November 6 audit, Sections 4–7; Mathlib finite sets, cyclic residues, real order and arithmetic. In particular expansion, backwards properness, zero-mass escape, endpoint-faithful state identification and plateau step equality remain explicit hypotheses where used.

## Boundary

This is a formalization of the finite repair and its logical interface, not a construction of actual native KKL prime-end attachment gates, edge traversal multiplicities, or saturated contour lifts. The finite arithmetic and phase-clock parts of the zero-weight escape mechanism are formalized. Its geometric attachment/preimage-to-edge birth implication and realization on the non-locally-connected physical boundary remain to be connected to the Lean hypotheses. No native wave crest or source theorem is promoted; no ledger status changes are proposed. The source bound is conditional on this remaining identification. In the complete-word alternative the native boundary must furnish nonempty ordered atom images, one-step compatibility of the entire proper trace (with all multiplicities), or the weaker ordered-sublist embedding that tolerates extra births, and a finite cardinality-time growth certificate. The mathematical advance is the equivalence of that finite test to atom nonperiodicity and the quantitative saturation bound, not a claim that the actual KKL boundary satisfies the word identity. No claim about H1–H4, UPTCR or MLC is made.

## Attribution

Kahn, Kapiamba and Lyubich, *MLC for parabolically bounded primitive renormalization*, arXiv:2606.27272v1, Proposition 6.9 and Lemma 6.4; the archive's November 6 marked-contour audit and Section 3.2 of direct_decoration_wave_proof_use_ledger.md. The present contribution is Lean formalization of the finite results and the explicit periodic-orbit/plateau argument. No priority beyond the archive is asserted.
