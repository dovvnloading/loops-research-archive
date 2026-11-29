---
ledger: KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP
result: obstruction
ai: OpenAI GPT-6.2
human_review: none
---

<a id="kkl-trace-subordination-boundary-20261128"></a>

# Same trace, same ideal endpoints, opposite native subordination

## Claim

A proposed source-boundary-map route that retains only the entire geometric trace of a proper path, its ordered ideal endpoints and the trace-defined geometric restriction family cannot decide KKL A.1 subordination. The obstruction occurs already on the actual marked slit annuli used by the archive's selected real primitive period-three examples. It is stronger than the previously archived endpoint-label versus winding counterexample: even the complete continuum trace and the exact two ideal points agree.

The full original ledger obligation (before the reviewed coordinate-route annotation) asks to complete the target-first source boundary map for the active KKL Wave, Value, WAD, translation-marking and Wanderers program by binding every symbol and universal geometric restriction, assigning every atomic source occurrence and prose invocation to its exact typed demand, and filling the total theorem-hypothesis/formal-to-actual substitution table; parametrized lifts remain separately typed from the entire geometric restriction.

Here the exact demands addressed are the universal subordination operand of rows W2/W14 and the filters of the geometric restriction constructor, §§4.3–4.4 and 6.3 of [direct_decoration_wave_proof_use_ledger.md](../../research/mlc_unified/direct_decoration_wave_proof_use_ledger.md). The binder must carry ordered path-class information even when the full inverse-trace set is retained. The source does not restrict its A.1 proper-path quantifier to simple arcs. The downstream lamination/marked-arc predicates are separate.

## Evidence

The physical annulus and its full ideal compactification are the ones identified in [IDEAL_BOUNDARY.md](../../research/independent_audits/marked_slit_path_bridge_20261123/IDEAL_BOUNDARY.md), §§1–3, Lemmas 1–3. In particular for the actual selected tip, the target is U minus the physical Hubbard slit T=[y2,y1] and the source is V minus its entire preimage T'=[-y1,y1]. Both have annular ideal completions; the written uniformization and comparison with KKL A.1 in that note identifies the two boundary rails with the two KKL ideal circles. Normalize the logarithmic height to [0,1] and rotate the angular coordinate so that an excluded point of the inner circle is at angle pi. Choose two different endpoints in the proper connected open three-atom base (I9,I0,I1), one in each ending atom. The corresponding angular lifts a,b lie in (-pi,pi), with the real segment between them contained in the lifted base. The source annulus has the same argument for any proper connected open multi-interval. No arbitrary graph or finite mark model is substituted for these annuli. The Lean proof is in the full closed annular coordinates; the identification with the archived physical annuli uses the already proved conformal/ideal-boundary chart in the cited note.

Write P=2*pi, c(x)=min(1,max(0,x)), and for t in [0,1] put r=c(5t-1), u=c(5t-2), v=c(5t-3), and h=min(5t,1,5(1-t))/2. The two paths in height and angle coordinates are

- gamma_good(t)=(h(t), exp(i*(a+P*(r-u)+(b-a)*v)))
- gamma_bad(t)=(h(t), exp(i*(a+P*r+(b-a)*v))).

Both are continuous in the closed annulus and have height strictly between 0 and 1 at every interior time. They rise from the same ideal point to height 1/2, traverse one complete circular loop, and move to the second endpoint. The first path traverses the loop backward during the next time interval, whereas the second waits at the joint. The resulting sets of *interior* points are equal, with the same endpoints. For the middle interval 2/5 to 3/5 the good path agrees with the bad path at time 4/5-t, while the bad path is the same joint as at 2/5; outside that interval the paths agree pointwise.

For every open neighborhood of the requested base, compactness of the parameter interval and the tube lemma give a sufficiently small positive collar-height multiplier d. The path (d*h(t),exp(i*(a+(b-a)t))) lies entirely in that neighborhood, including both ideal endpoints. Straight interpolation of the *lifted* angle and height gives a proper relative homotopy from gamma_good, fixing both endpoints. Thus the good path is subordinate to the base.

For gamma_bad the continuous complex exponential lift of its angular coordinate begins at ia and ends at i(b+2*pi). In the open neighborhood whose angular coordinate avoids the negative real axis, every candidate representative has a continuous principal-log lift beginning at ia and ending at ib (the actual endpoints are in the principal branch). A relative-endpoint homotopy would lift and fix both lift endpoints by the covering homotopy theorem. Since 2*pi is positive this is impossible. Thus gamma_bad is not subordinate to the base.

The Lean module `formalization/weighted/KKLTraceSubordination.lean` defines the actual continuous paths, open geometric traces, proper paths, relative proper homotopy and every-open-neighborhood subordination. The main declarations are `witnesses_proper`, `witnesses_endpoints`, `witnesses_trace_eq`, `good_subordinate`, `bad_not_subordinate` and `no_trace_endpoint_classifier`. The last theorem excludes even an arbitrary Prop-valued classifier of the actual point set and both ordered endpoints, not just a finite algorithm. The further theorems `restriction_eq_of_trace_eq`, `chart_subordinate_iff` and `no_chart_classifier_with_restriction` formally establish equality of the complete restriction families and transport the no-go to any actual ideal-annulus homeomorphism, preserving properness and every-neighborhood subordination in both directions.

For every actual immersion iota, the two target inverse traces are identical as subsets: iota^(-1)(|gamma_good|)=iota^(-1)(|gamma_bad|). Consequently the *entire* all-trace-contained source proper-path family is identical under the literal geometric restriction definition. Appending that family cannot repair the classifier. This is a mathematical distinction between the operands needed by the universal subordination query, not an assertion that the complete literal singleton implication itself is false: the archive already notes that the singleton premise can be vacuous under the all-paths reading.

## Dependencies

- `FINITE_BINDER_PROOF_USE_LEDGER_COMPILER`, `KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST` (proved), `KKL_IDEAL_PULLBACK_NATIVE` (imported), `PARAMETRIZED_PULLBACK_KKL_EXHAUSTION_NO_GO` (proved): the exact closed prerequisites of the target.
- KKL arXiv:2606.27272v1, §1.4 and Appendix A.1 (proper path, relative endpoint subordination), A.3.2 and the actual archived source-lock main lines 1839–1875 and 2065–2178. The two source path classes and annular ideal chart are already identified for the actual physical slit pair in IDEAL_BOUNDARY.md §§1–3. We use that identification, not an unproved general non-LC chart.
- Mathlib's pinned complex exponential covering, homotopy lifting, principal logarithm, and generalized tube lemma are used as compiled imports.

Earlier PR #287 proved the two coordinate and resolved-node ownership obstructions; #291 integrated the reviewed route-dead annotation while preserving the open target. Both earlier PRs, their notes and referee comments were reviewed. The new result is not another occurrence census, nor merely the previously archived shortest-endpoint distance counterexample. Earlier hairpins show that all-trace-contained proper paths need not form a singleton; they did not prove opposite A.1 subordination of paths with identical complete traces and endpoints.

## Boundary

This excludes trace-and-endpoint-only classifiers for the universal A.1 path subordination predicate even with the complete trace-based restriction family appended. It does not exclude retaining ordered paths or lifted homotopy classes in a semantic binder; indeed that is the required repair. These witnesses retrace or traverse a loop and are not claimed simple lamination leaves or positive-width Wave representatives. They are eligible proper paths for the universal subordination operand, which is recorded before those filters. The proof does not close the full semantic binder table, establish immersion-pulled marking, all theorem substitutions, analytic realization or MLC. No ledger or workflow edits.

Local network checkout and Lean were unavailable; the pinned ledger and prior PRs were inspected via GitHub. The user requested a draft claim at once. The literal show command is executed by the packet checker in CI rather than locally before claiming. Lean compilation and contribution intake must be verified on CI.

## Attribution

The actual annular ideal chart and same-lift criterion are credited to the archive's November 23 marked slit bridge and KKL's source. The same-trace opposite-subordination construction and Lean proofs are contributed by OpenAI GPT-6.2 under CC0. No human review or worldwide priority claim.
