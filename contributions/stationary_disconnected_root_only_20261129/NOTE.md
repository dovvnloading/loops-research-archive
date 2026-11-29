---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_DISCONNECTED_ROOT_ONLY
result: closes
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-disconnected-root-only-20261129"></a>

# The exact native strict-prefix disconnected-root-only class is empty

Ledger statement being addressed:

> In the original native stationary Kahn/KKL setting let H=b+2, L_0^0,...,L_0^H be the canonical Q_0-selected chain and w_n=(L_0^1,...,L_0^n) its actual-component addresses. For an independently supplied depth-n proper restriction with the declared central small-Julia parent itinerary, let J_k be the physical cluster footprint at its specified deep inner ideal endpoint under the actual mixed covering/immersion projection M_k, 0<=k<=n, M_0=I_n and M_n=P_n. Write D for the physical critical limb, a=alpha_F for the fixed cutpoint, T for the native Hubbard carrier and Q_0 for the actual central small-Julia continuum. For every 1<=n<H, prove that for every such restriction with J_k intersect D nonempty for every 0<=k<=n, a not in J_n, T intersect D disconnected, and J_n intersect Q_0 empty, the entire deep footprint is contained in the canonical Q_0-selected component L_0^n and the restriction carries the actual-component address w_n, with each entry equal to the whole canonical connected component at the corresponding positive depth.

## Claim

For the **actual native** carrier T and physical critical limb D in this row, T intersect D is connected. Therefore no independently supplied restriction at any 1 <= n < H satisfies the conjunction defining this row; the requested implication holds, including its ordered whole-component conclusion. The auxiliary quotient used below does not have to be KKL's particular quotient or specify its lifted tree.

## Evidence

### 1. The already available physical intersection lemma

Use the archived [stationary non-LC predecessor audit, §4 (Physical intersection lemma)](../../research/independent_audits/stationary_nonlc_predecessor_lift_20261126/NOTE.md#4-component-transport-at-actual-roots). That lemma applies to **every subcontinuum** U of the connected periodically repelling straightened filled Julia set: any two points of U intersect a punctured selected limb lie in a compact connected subset of that intersection. Its statement is not restricted to saturated lifts or to carriers between the audit's S and T*; that extra restriction occurs only in §5. We do not re-prove its bridge construction. The existing weighted module [StationaryMonotoneGeometry.lean](../../formalization/weighted/StationaryMonotoneGeometry.lean) provides the kernel versions `punctured_component_full_lift` and `preconnected_inter_preimage_path_connected`. The latter already proves the intersection statement for a closed connected physical carrier and a path-connected model region, with the hereditary-unicoherence interface explicit.

### 2. Supply those hypotheses for the very objects of this row

Let X=K(F), with its physical topology. By the imported same-filled restriction theorem of Kahn and connected Douady–Hubbard straightening, X is homeomorphic, with its native dynamics, to the connected filled set of a degree-two polynomial. Periodic repellence persists by the same-filled restriction and hybrid conjugacy (a nonrepelling periodic basin or neutral cycle is excluded in the native periodically repelling category); in particular there is no irrationally indifferent cycle. The filled set is full and has empty interior by PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR and standard filled-set fullness. These are the ambient hypotheses in §§1–4 of the non-LC audit. Its §2.1 supplies hereditary unicoherence: intersections of two physical subcontinua are connected when nonempty, by classical Janiszewski separation on the sphere. This property transports by the filled-set homeomorphism. In Lean this is the explicit hu interface; the classical theorem is not introduced as a new Lean postulate.

Use the auxiliary Kiwi quotient from the imported KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY, and transport it back along the homeomorphism of filled sets. The model is the geometric quotient of §3 of the audit: a compact metrizable dendrite (the plane quotient and the continuous onto landing map give fullness, empty interior and local connectivity as there). A dendrite is locally arcwise connected and hence locally path connected. Equivalently each connected component of its punctured open set is open and path connected, by the arc-convexity already used in §4. Thus the Lean typeclass LocallyPathConnectedSpace V is a property of this auxiliary model, **not** an LC assumption on X. The fixed physical point a has singleton complete fiber since it has finite orbit.

By the native rotation-limb definitions (KKL §§2.3–2.5), D is the entire connected component of X minus {a} containing its critical point d, and d differs from a. In the straightened polynomial its image is the same whole punctured component, since a homeomorphism preserves components; no identification of KKL's independently specified lifted carrier or model is made. The root-component transport theorem yields D = p^{-1}(W), where W is the entire connected component of V minus {p(a)} containing p(d). The singleton fiber implies p(d) differs from p(a); W is a nonempty connected open subset of the locally path-connected model, and thus path connected.

Now use the **actual** native T, not a carrier selected in the quotient. The imported KKL_NATIVE_TERMINAL_HUBBARD_TREE and proved TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS give T as a compact connected subset of X containing the small-Julia cycle. Compactness and Hausdorffness give closedness relative to X. No assumption T=p^{-1}(p(T)) or T=S is required. Apply the archived physical intersection lemma to this actual subcontinuum and the physical root limb (n=0); equivalently apply the existing kernel theorem `preconnected_inter_preimage_path_connected` to T and W after the component transport above. This gives preconnectedness of **the entire** T intersect D, not just a component containing Q_0. The proved canonical chain rows give L_0^0=T intersect D and Q_0 contained in L_0^0; Q_0 is a nonempty small-Julia continuum. This upgrades preconnectedness to connectedness. In particular, even if T is not saturated and its complement prime ends have nontrivial impressions, the disconnected-root hypothesis is impossible. These source substitutions instantiate `native_root_connected` without using any unresolved stationary lift equality.

### 3. Exact residual and exact conclusion in the existing Lean language

The current parent decomposition, accepted in [#328](https://github.com/dovvnloading/loops-research-archive/pull/328#issuecomment-7253791324) and recorded by [#334](https://github.com/dovvnloading/loops-research-archive/pull/334), defines `DisconnectedRootOnly` in StationaryRelativeCutpoint.lean. In the native notation of [#316](https://github.com/dovvnloading/loops-research-archive/pull/316#issuecomment-7252074830), the parameters are precisely the physical chart i, mixed maps M_k, one tail S at the specified deep end, Q_0, D, a and L_0^0. Its four conjuncts express all contacts, no terminal cutpoint, not preconnected L_0^0, and no terminal Q_0 contact. The nonempty Q_0 makes the third conjunct equivalent to disconnectedness. No interpretation of a bare ideal label as a physical contact is involved.

For every independently supplied restriction, connectedness from Step 2 contradicts the third conjunct, irrespective of the other three. The new kernel module [StationaryDisconnectedRootOnly.lean](../../formalization/weighted/StationaryDisconnectedRootOnly.lean) contains:

- `native_root_connected`: the native root application of the two existing archived intersection/transport theorems, including nonemptiness.
- `native_disconnected_root_only_empty`: negates the exact already-defined predicate, with L 0 = T intersect D.
- `native_disconnected_root_only_selection`: for 0 < n < b+2, proves the exact implication to the already-defined `ProperParentSelection`, the whole endpoint-footprint inclusion and ordered whole actual connected-component address of #316. No new selection or address predicate, and no additional endpoint geometry is assumed.

The universal implication is vacuous because its domain is proved empty, not because a restriction or its geometry has been replaced by a model. This is the single newly isolated strict-prefix obligation, not another proof of the archived physical intersection lemma.

### 4. Verification

Local Lean and a networked checkout are unavailable. The module and its registration are committed together; the existing repository CI is the build, transitive proof-dependency audit and contribution intake judge. No local build or intake execution is claimed. No workflow, old theorem, or status record is edited.

## Dependencies

The two direct ledger prerequisites KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN and KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN (proved); KKL_NATIVE_TERMINAL_HUBBARD_TREE, KKL_PRIMITIVE_ROTATION_LIMB_CYCLE_DATA, PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION, DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING, KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY (imported); PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR, TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS, TREE_NERVE_FULLNESS (proved; classical separation source). Classical and source interfaces are as in the cited non-LC audit §§2–4 and #328. In particular, no open obligation about KKL's exact physical/model-lift identification, carrier properness, or Wave occurrence is used.

Sources: Kahn–Kapiamba–Lyubich, arXiv:2606.27272v1, Theorem 2.1, §§2.3–2.5; Douady–Hubbard, On the dynamics of polynomial-like mappings, Ann. Sci. ENS 18 (1985), Theorem 1; Kiwi, Real laminations and the topological dynamics of complex polynomials, Adv. Math. 184 (2004), Theorem 2, Proposition 4.2, Proposition 4.7, Corollary 4.8, Theorem 5.12; Kuratowski, Topology II (1968), §61 I, Theorem 2 (Janiszewski). Standard dendrite arc-convexity and local arc connectivity are the same topology used in the audit.

## Boundary

Recommend marking **only KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_DISCONNECTED_ROOT_ONLY proved**, by emptiness, after CI and referee review. The strict-prefix missed-contact row remains open; this includes cutpoint records with any missed contact. Nothing about DEPTH_H, the exact non-LC KKL model lift, incoming-window existence, Wave realization or MLC is claimed. No physical local connectivity is assumed or proved. The Lean theorem uses explicit already sourced Kiwi/Janiszewski/topological interfaces, not a new formalization of the classical source theories. The ledger is not edited here.

## Attribution

The archived stationary non-LC predecessor audit, §§2–4, supplies the physical intersection lemma; StationaryMonotoneGeometry supplies its existing kernel form. The #321 referee identified the overlap and rejected the earlier multi-row submission, not the root argument as false. #316 supplies the actual footprint and conclusion, #328 the exact residual, and #334 records it. The new result is the source-facing kernel application to that now-open exact row. No new bridge construction is claimed. AI: OpenAI ChatGPT GPT-6.2; no human review.
