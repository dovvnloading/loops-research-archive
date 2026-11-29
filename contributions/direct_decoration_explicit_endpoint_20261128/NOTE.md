---
ledger: DIRECT_DECORATION_END_PRIME_END_COFINALITY
result: counterexample
ai: OpenAI GPT-6.2
human_review: none
---

<a id="direct-decoration-explicit-endpoint-20261128"></a>

# Explicit constant-left endpoint: actual whole-trace noncofinality

Ledger statement:

> For every direct-decoration infinite address, construct the actual multisector Bottcher angular footprint with compatible inverse lifts and prove that the exterior traces of the nested puzzle cylinders form a fundamental chain cofinal at one external prime end, including endpoint addresses, so that its impression is exactly the nested end fiber. Protection against collars, obstacles, and enlargement is separate.

## Claim

The literal cofinality clause fails on the explicit ambient q=2, n=1 decoration of the real nonattracting 3/9 Misiurewicz tip, for the infinite address LLLLL... . For every depth m, the actual physical exterior trace contains points at both external prime ends 1/3 and 2/3, at a common strictly positive height. Their circular distance is exactly 1/3. Consequently no trace at any depth is contained in the image of the angular-height wedge of radius 1/6 around any external prime end. This is failure of the forward half of the claimed fundamental-chain cofinality, independently of impression equality. The new Lean module formalizes the infinite physical-cylinder implication using the already source-realized first-level data. It does not assume multisector transport or an angular footprint at any deeper level.

## Evidence

**Explicit source instance.** Write P_j(c)=f_c^j(0), f_c(z)=z²+c, and take the unique real root of P_18(c)+P_9(c)=0 in the dyadic bracket

(-607918036626757496169199575185708826140 / 2^128,
 -607918036626757496169199575185708826139 / 2^128).

This is the previously certified parameter of research/independent_audits/period27_misiurewicz_tip_ray_access_20261106.md, Theorem A, with exact preperiod 10 and repelling period 9. It is not the period-27 center. In research/independent_audits/kl_tip_primitive_puzzle_and_localization_20261106.md §2, the dividing vertex alpha has rays 1/3 and 2/3 and the other vertex -alpha has 1/6 and 5/6. The strict first-escape inequalities establish q=2, n=1, P=Y^1 and the selected disjoint depth-three pieces L=Q^alpha and R=Q^(-alpha) inside P. The terminal root and first-child construction are source-identified in research/independent_audits/tip_kl_terminal_first_child_20261106.md §§1,4–6. The critical piece between L and R has vertices -t,t with f²(t)=-alpha, where the actual pairs at -t,t are (7/24,17/24), (5/24,19/24); see research/independent_audits/tip_puzzle_ray_tree_20261106.md §§1–3. Thus the first left piece between alpha and -t has the closed exterior arcs [7/24,1/3] and [2/3,17/24]. Every ray is truncated at the equipotential height H of L, so its exterior is precisely the chart image of these arcs times (0,H]. This finite source datum also follows directly from the table in the already merged #156, §5; no infinite-angle conclusion from that note is assumed.

**Kernel proof.** The module formalization/weighted/NativeDecorationEndpointCounterexample.lean uses the actual QuadraticEscape.orbit and LoopsDecorationCriticalCycle.filledLocus. The latter is the zero locus of the actual escape potential, already identified with bounded orbits. Its normalized exterior chart is the inverse Böttcher coordinate, with positive-height injectivity, image equal to the complement of the filled locus, and f² acting as (theta,h) ↦ (4 theta,4h). Those classical analytic chart identities and the first-left finite ray/equipotential incidence above are source inputs, not newly constructed in Lean. In the source compactification, Q_w=phi_w(P), and Q_(bw) is contained in Q_b and maps onto Q_w under f². The theorem cylinder_eq_native proves from these properties and injectivity on the two selected pieces that Q_(bw) is exactly Q_b intersect (f²)^(-1)(Q_w). Hence the recursive closed cylinders in the new module are proved equal to the actual given cylinders of the obligation, not merely to a freely chosen symbolic model.

1. lowerRay_fixed and upperRay_fixed prove the multiplication-by-four identities on Mathlib's actual unit-turn quotient circle. endpoint_distance computes the quotient-circle metric, exactly 1/3. lowerRay_firstLeft and upperRay_firstLeft establish membership at the two endpoints of the actual finite left-piece angular arcs.
2. all_left_ray proves physical membership at every prefix by the selected inverse-preimage recurrence, with common cap H/4^m (defined recursively). cap_pos and cap_le prove this height positive and within the first-piece cap. actual_tip_all_left_rays combines the two concrete angles and the cylinder identification. It needs no further chart rectangles, sector ranks, deep ray incidence, shrinking rates, endpoint landing theorem, or impression hypotheses.
3. actual_tip_all_left_not_cofinal uses the genuine exterior trace Q_m minus filledLocus, not a proposed angular image. Positive-height chart coverage makes the two points exterior. Chart injectivity forces their original angles if both physical points were in a wedge at theta. Both distances to theta would be strictly less than 1/6, contradicting the triangle inequality and the exact 1/3 separation. This refutes even forward cofinality, so the whole-chain assertion and thus the conjunction in the ledger cannot hold.
4. physical_cofinal_iff also proves agreement of this physical formulation with the repository's established PrimeEndSectorFilters.Cofinal when an exact angular-height representation is available. The contradiction itself does not assume that additional representation.

**Reproduction.** Run python code/contribute.py show DIRECT_DECORATION_END_PRIME_END_COFINALITY; python code/contribute.py check; and from formalization/weighted, lake build NativeDecorationEndpointCounterexample. The existing weighted workflow builds the registered source and performs the full transitive dependency audit. This environment has no local Lean executable or working network Git checkout; the new source is a candidate until exact-head CI reports successful compilation and audit. The contribution intake runs the unchanged checker; check_target.py runs the actual show command and checks the target and prerequisite statuses. The source registration reproduces the lean-add edits via the GitHub connector because the local checkout is unavailable.

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION (proved), specifically research/mlc_unified/virtual_cantor_pullback_compactification.md §§3,5 and Theorem 7.1 (closed selected pullbacks, first-letter containment and image equality); KL_DECORATION_ESCAPE_PUZZLE (imported), Kahn–Lyubich, *A priori bounds for some infinitely renormalizable quadratics: II. Decorations*, arXiv:math/0609046v2 §2.1 pp. 5–6, Lemma 2.1, source ray puzzle and branches; FIRST_DECORATION_SCALE_ESCAPE_ATLAS (proved); PRIME_END_RETURN (proved). Classical exterior uniformization: Milnor, *Dynamics in One Complex Variable* (1991 notes), §17 Theorem 17.3, §18 and Lemma 18.7. The finite native example and its first-level ray incidence are the source-realized data cited above; the kernel proof is a theorem for every such actual source package. No open ledger obligation is an input, and the whole-trace cofinality or the deeper multisector identification is not assumed.

## Boundary

The proposed ledger change after successful compilation and review is to replace the universal whole-trace single-prime-end clause, not to mark it proved. The existing written #156 example supplies the analytic realization; this contribution's Lean proof checks the infinite noncofinality argument on the actual cylinders as identified from source hypotheses, rather than independently constructing the complex uniformization, parameter or ray-landings inside Lean. This is an explicit-address counterexample to the ledger as written, not another obstruction to the common-affine route. It does not prove the corrected universal multisector footprint/impression theorem, the ordinary versus one-sided track classification at every address, protected collars, end blowup, marking transfer or MLC. No status files are changed.

## Attribution

The counterexample itself and the actual first-stage table are due to the archived #156 written audit, and the earlier November 6 source-realization notes. The new contribution is the kernel formulation and proof of failure of the physical whole-trace cofinality assertion at the explicit address, including the selected-cylinder identification and exact quotient metric separation. No new worldwide mathematical priority claim. Earlier matching PRs #156, #193, #196, #201, #206, #211, #221, #285 and #290 and their referee decisions were examined. #193 and #201 establish conditional filter/transport lemmas but do not instantiate the explicit native counterexample; #196's analytic extension failed compilation; #206, #211 and #285 give conditional rank and impression results; #221 treats a different disconnected regime; #290 was rejected because a quantitative affine-rate obstruction did not refute or decompose a remaining ledger clause. The present proof instead targets the literal forward cofinality condition directly. OpenAI GPT-6.2; human review none. CC0.
