---
ledger: KKL_BOUNDED_VISITS_INTERVAL_GROWTH_REPAIR
result: partial
ai: ChatGPT GPT-6.2 (OpenAI)
human_review: none
---

<a id="kkl-bounded-visits-20261129"></a>

# KKL bounded visits: native static count and strictly indexed repetition

Ledger statement being addressed:

> Prove the marked-interval combinatorial-growth implication used by KKL’s bounded-visits lemma: establish the exact at-most 6b+k-1 count for length-k multi-intervals meeting the critical limb, obtain correctly indexed repetition only from a strict pigeonhole excess, and prove an interval-level no-periodicity or strict-growth statement. Global Perron-Frobenius expansion lambda_F>1 alone may not be cited as excluding a periodic marked interval.

## Claim

The proposed decomposition treats the count and the repetition independently of any dynamical substitution assumption; the remaining dynamical step is no periodic nonempty proper multi-interval of the native contour. This packet formalizes the static steps on actual subsets of the inner ideal circle, including the full boundary distinction. Kernel verification is pending CI (Lean and a network-enabled local checkout are unavailable).

## Evidence

1. **Source dictionary.** Kahn–Kapiamba–Lyubich, *MLC for parabolically bounded primitive renormalization*, arXiv:2606.27272v1, sections 2.5, 3.2, 4 (Lemma 4.8), 6.1 (Propositions 6.5–6.9), and Appendix A.1, https://arxiv.org/html/2606.27272v1. Use their native ideal marking of the inner Carathéodory boundary of the Hubbard tree. The imported row KKL_NATIVE_TERMINAL_HUBBARD_TREE supplies that finite marking. It is a finite marking of a circle, not a claim that the physical continuum is a circle or locally connected. Number its open atoms in positive circular order starting at the first atom of the critical limb. There are M atoms and M endpoints; label an actual point by the atom it belongs to, or by the immediately following atom for an endpoint, and record an endpoint bit. This is the data of NativeMarking on the actual ideal boundary X. Each atom is nonempty, and each endpoint exists. KKL's limb definition immediately before Lemma 4.8 makes the critical limb a connected open multi-interval, of length r with 1 <= r <= M and r <= 6b. The last inequality is the elementary source count: the limb hull has at most b+1 marked vertices, other vertices have degree at least three, so the tree degree sum gives at most 2b-1 edges; the side count (4.10) gives at most 2((2b-1)+b) <= 6b. The Lean theorem limb_bound_from_tree_counts derives this inequality from the tree degree sum, the edge/vertex identity and the side count. No assumption about the dynamics of marked intervals is used here.

2. **Actual sets, including endpoints.** Appendix A.1 defines multi-intervals by connectedness, openness and union of marking atoms and endpoints. For a proper nonempty such set, cut the circle at an omitted point. Its two extremities must be marked endpoints (an extremity in an open atom would split that atom). Connectedness forces every intervening atom and openness forces every interior endpoint; no other point can belong to it. Thus it is precisely the actual set given by NativeMarking.run for the unique starting atom and its length k. In the coordinates above, an atom index i lies in the run from s exactly when s <= i < s+k or i+M < s+k; an endpoint with that index is included exactly when it is not the initial endpoint. This also handles k=M: there are M distinct punctured circles, not one atom-set state. Conversely those runs are connected open unions of the source marking cells. The full circle is an additional length-M multi-interval (A.1). This establishes the coordinate dictionary directly on the native ideal circle, without any model-to-physical transport assertion. The Lean theorems atom_subset_run_iff, run_source_length, and lengthK_has_source_length show that the coordinate length is exactly the count of actual open marking atoms contained in the set, as in A.1. The theorems meets_iff_start, run_start_injective, run_ne_full, and criticalStates_spec check the set operations, distinction and finite enumeration. The elementary topological identification of a connected open marked interval with its ordered run is explained here, rather than a formalization of the analytic construction of the KKL prime-end circle.

3. **Step (i).** For a proper interval of length k meeting the critical limb, the start satisfies s<r or M<s+k. Conversely either condition gives a shared open atom. The exact number of starts is min(M,r+k-1), proved by two finite injections (goodStarts_bound, goodStarts_exact), and run_start_injective makes this an exact count of actual sets. critical_count_exact includes the extra full circle only at k=M; it is still within 6b+k-1 since b>=1 and M+1<=6b+M-1. count_step proves the ledger bound. This handles an endpoint case omitted in the previous proper-interval count.

4. **Step (ii).** Given N distinct encounter times m_j in increasing order and N>6b+k-1, on a length-k plateau the map j -> I_(m_j) lands in criticalStates. The finite pigeonhole theorem produces two distinct positions; orient them by their order. repetition_step concludes s<t, m_s<m_t<=n and I_(m_s)=I_(m_t). No repeated interval is inferred from equality of sample size and the bound.

5. **Decomposition.** NoPeriodicityStep is the remaining named native dynamical statement. plateau_from_steps uses the indexed equality and the iterate-add law to exhibit a return of the proper interval at time m_s with positive period m_t-m_s. bounded_visits_decomposition packages the independent proved count and repetition statements with this implication. When the source iteration stays proper and its length is nondecreasing, failure to grow is a constant-length plateau, so this is the precise combinatorial step required in Proposition 6.9. The whole-boundary case must be read as growth-or-saturation: the full boundary is allowed by A.1, and its image is itself. The source's unrestricted strict-growth wording cannot hold there, as the earlier audit notes.

6. Lean file: [KKLBoundedVisits.lean](../../formalization/weighted/KKLBoundedVisits.lean). Build target KKLBoundedVisits in formalization/weighted. The registration mirrors contribute.py lean-add; local command execution on a complete checkout is unavailable in this session. No compilation claim before CI.

## Dependencies

- KKL_NATIVE_TERMINAL_HUBBARD_TREE (imported finite native marking).
- KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST (closed prerequisite, not used as a dynamical theorem).
- Source Lemma 4.8 and Appendix A.1, with the elementary count and coordinate argument above. No use of the unproved Proposition 6.5 as a premise for (i) or (ii).

## Boundary

The ledger should remain open pending kernel verification and review of this decomposition. If accepted, split the row into the proved static count and strictly indexed repetition, and the remaining native proper-interval no-periodicity. The native operator identification required by #183 is not proved. In particular a side of a non-locally-connected small Julia continuum is an ideal interval, not automatically an arc of the physical carrier; even in the locally connected case vertex sectors must not be identified with edge sides. A rigid-atom proof needs to deal with both, as well as the saturated pullback identity. Neither global Perron–Frobenius expansion nor empty interior establishes this. No claim is made about MLC, H1–H4, or the full wave lemma.

## Attribution

KKL (source above); archive audit research/independent_audits/interval_growth_repair_20261106.md, especially its exact proper-run count and endpoint convention; PR #183 for the rigid-atom criterion and the explicit unresolved native identification. The earlier draft was reviewed through the connected GitHub discussion endpoint, which returned no comments or reviews in this session. The new contribution is the Lean statement of the native static steps and their combination with the remaining proper-interval condition, with full-boundary count handled separately.
