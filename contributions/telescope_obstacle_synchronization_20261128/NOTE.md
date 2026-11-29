---
ledger: MAPPING_TELESCOPE
result: obstruction
ai: OpenAI GPT-6.2
human_review: none
---

<a id="telescope-obstacle-synchronization-20261128"></a>

# No finite separated obstacle synchronization for a closed physical return

## Claim

For the actual ordinary quadratic polynomial (f_c(z)=z^2+c), let (F=f_c^{n+1}) be any positive return iterate and (K_c) its filled Julia set. In the periodically repelling regime (K_c) has empty interior. Let (B\subset K_c) be any compact forward-invariant obstacle packet containing the critical point, with finitely many connected components and at least two distinct components. Then there exists an actual connected component (X) of (F^{-1}(B)) disjoint from **all of** (B). In particular (F^{-1}(B)\not\subset B).

This excludes the stationary finite obstacle-synchronization route to the relative-cover embedding clause of `MAPPING_TELESCOPE`: one cannot finish the proposed repair by adjoining a finite collection of disjoint physical Julia obstacles and using that enlarged packet on both sides of the same closed return, while retaining distinct original primitive cycle components. The statement ranges over arbitrary such enlarged packets, not just the first excess component or a fixed finite number of pullback levels.

The precise ledger statement is: Every actual finite virtual stage cycle admits compatible selected relative-cover lifts that are embedded on relatively compact Jordan cores, preserve the full component and deck-phase route, and retain the propagated critical value after the unique quadratic stage, so that the planar critical-spine compiler produces a closed degree-two selected return.

The route addressed is explicitly proposed in [kl_canonical_localization_forced_collision.md, §9(2)](../../research/mlc_unified/kl_canonical_localization_forced_collision.md#9-replacement-invariant) as obstacle synchronization. The physical complementary source of the ordinary primitive canonical return is (U^p\setminus F^{-1}B); its target is (U^0\setminus B), with (p>1). The marked packet includes the original primitive little-Julia cycle, contains zero, and has distinct connected components if it preserves the cycle as separated obstacles. A closed stationary repair demands forward closure and that no new pulled obstacle be omitted. All preimages of subsets of the actual filled set lie in that filled set and hence within the ordinary pullback domain (U^p). The new theorem excludes that finite stationary repair, not just the original unmodified packet.

## Evidence

**Stronger cyclic version.** The module also proves `covered_packet_card_drop` for arbitrary distinct source/target packets A and B. If every actual full-return pullback component of B meets A, the forward component count cannot increase; if B has at least two components, it strictly decreases. This uses the same two induced surjections as the stationary argument. A finite cyclic sequence of such positive actual iterates cannot return to its initial packet with two or more components, because the counts cannot increase anywhere and the last arrow must strictly decrease them. The theorem `cyclic_packet_has_excess` therefore exhibits an actual stage and a whole pulled component missing its old source packet. This removes even the stationary-packet restriction from the full-physical-pullback obstruction. No zero-membership condition at the intermediate stages is required. Each stage may use its own positive physical iterate clock.


`formalization/weighted/TelescopeObstacleSynchronization.lean` uses the archive's actual `quadraticFilled` and actual complex polynomial iterates. The central declarations are `opposite_components_distinct`, `finite_packet_has_excess`, and `no_finite_synchronized_packet`.

1. For any compact (B\subset K_c), (S=F^{-1}(B)) is compact by properness, and (S\subset K_c) by complete invariance. Every connected component (C) of (S) is compact and full by the established empty-interior filled-set fullness theorem. No local connectivity is assumed.
2. Choose a point (y) in a connected component of (B) other than the one containing (F(0)). The latter belongs to (B) by forward invariance and the critical-point condition. By surjectivity of the genuine polynomial iterate there exists (x) with (F(x)=y); evenness gives (F(-x)=y). If the two points belong to the same component (C\subset S), reflection sends (C) to itself (the archive's exact reflected-pair component lemma). A reflection-invariant full continuum contains zero (the archived logarithm obstruction). Continuity then places (F(0)) and (y) in the same component of (B), contradiction. Thus the map on component quotients induced by (F:S\to B) is not injective.
3. Assume every connected component of (S) meets (B). Forward invariance gives (B\subset S); inclusion induces a surjection (I:\pi_0(B)\to\pi_0(S)). The return itself induces a surjection (G:\pi_0(S)\to\pi_0(B)) since (F:S\to B) is onto. The composite (G I) is then a surjective endomap of a finite set and hence injective. Since (I) is surjective, (G) is injective, contrary to step 2. Therefore some entire connected component of the actual source pullback is disjoint from the old packet. This does not assume that the new packet was formed by any particular enumeration, or that old components remain distinct in the pulled packet.
4. The no-synchronization corollary follows immediately since the excess component is nonempty. The precise exclusion is that no finite compact separated stationary obstacle packet as described can satisfy the full backward-closure condition of the proposed route.

## Dependencies

- `PLANAR_CRITICAL_SPINE_TELESCOPE_COMPILER`, `RELATIVE_COVER_LIFT`, `STAGE_FORWARD_CLOSURE`: proved ledger prerequisites; they define the target interface, not assumed results of this packet.
- `KL_CANONICAL_LOCALIZATION_FORCED_COLLISION` (proved): original actual primitive canonical localization and explicitly proposed obstacle-synchronization repair. Its §§3–6 establish the finite full-pullback and peripheral-loop argument for its original physical obstacle packet; the present theorem is about all finite compact separated forward-invariant enlargements of such packets in the empty-interior filled set.
- `PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR` (proved): supplies the empty-interior condition in the native periodically repelling category. We state this condition explicitly, and make no assertion that arbitrary quadratic parameters satisfy it.
- Formal imports: QuadraticEscapeFullness, QuadraticComponentFiberDegree and their dependencies. They prove properness/surjectivity, complete filled-set invariance, compact subcarrier fullness, reflection of even-map components, and the center inclusion of symmetric full continua. Mathlib supplies connected-component quotient topology and finite-set surjection/injection.

## Boundary

The no-go is for **stationary full obstacle synchronization** on the actual ordinary polynomial canonical return, preserving a finite number of separate connected obstacles in (K_c=J_c). The cyclic version excludes even time-varying finite packets if the cycle closes literally and every arrow uses a full physical pullback with no completely new component. It does not forbid a selected collar avoiding the excess, a time-varying packet restricted to selected localizations, a retimed virtual block not satisfying the full-pullback condition, a sheet-resolved immersion, or a different authorized core. It does not claim that failure of backward closure by itself disproves every possible relative-cover lift. In the original canonical construction an isolated excess full component is the peripheral-loop witness; the new theorem shows the full-removal synchronization cannot terminate even with arbitrary finite-component additions. A general virtual-stage cycle realization, proof-used access completeness, preservation of selected phases, and the original ledger obligation remain open. No ledger modification or MLC claim.

The local environment could not clone GitHub (DNS unavailable) and has no Lean executable. I read the pinned ledger, source note, and earlier MAPPING_TELESCOPE pull requests and referee reports via GitHub, then opened the draft claim. The literal `python code/contribute.py show MAPPING_TELESCOPE` command is run by the packet checker in repository CI, rather than locally before claiming. Compilation and contribution check results must be established by CI, not asserted here.

## Attribution

Builds on Kahn's canonical localization and the archive's exact excess-component collision theorem; credits the prior MAPPING_TELESCOPE relative-cover and saturated-component work (#154, #186, #208, #215, #219, #223, #226) and respects the novelty exclusions of #235, #242 and #247. OpenAI GPT-6.2, no human review. No priority claim for the elementary component and finite-set arguments in isolation.
