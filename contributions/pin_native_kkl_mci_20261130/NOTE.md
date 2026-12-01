---
ledger: KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE
result: correction
ai: ChatGPT (GPT-6.2)
human_review: none
---

<a id="pin-native-kkl-mci-20261130"></a>

# Physical marked-component incidence: native definitions and exact carrier boundary

Ledger sentence being addressed (ledger.json, main at bd147216165eb9f6e7a7a8fe8197e2597996128d):

> Global physical line-1598 marked-core incidence MCI_b says that if the canonical selected L_0^b intersects the original physical Hubbard carrier T, then it contacts an actual component K of the primitive small-Julia cycle. The theorem is proved for locally connected physical K(F), and whole-continuum incidence is proved in the locally connected combinatorial model. The exact remaining model-lift route is the non-locally-connected selected full-preimage and geometric small-Julia-continuum correspondence theorem; an abstract vertex of the later finite-tree quotient is not a point of the geometric model.

## Claim

The flat module [Pin_KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.lean](../../formalization/weighted/Pin_KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.lean) defines a physical proposition on holomorphic planar maps, their actual restricted iterates, nonescaping sets and component chains. This corrects the freely supplied topology/maps/predicates of PR #341. There is one definitional theorem, `KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.statement_def`, with proof `Iff.rfl`. No proof of MCI is offered. **The non-LC carrier remains a specified concrete candidate, not certified as the original KKL carrier. Therefore this is not yet an exact pin for the entire native category.**

The intended source proposition is for every periodically repelling, prime-primitive, parabolically b-bounded psi-ql map of rotation 1/q with q>b and its canonical chain (H=b+2): if the depth-b selected physical component meets the original T, then there is an i in 0,...,P-1 such that the actual K_i meets that component. No local-connectivity restriction, finite-tree vertex, arbitrary model, full-lift equality or additional open conjecture is an antecedent. Contact, not containment, is the requested conclusion. The chain is defined recursively at every natural depth, in particular 0 through H; the statement concerns only depth b.

The exact Lean proposition in this packet (unfolding `Statement` once) is:

```lean
∀ (f iota : ℂ → ℂ) (U V W A B R S : Set ℂ) (P b q : ℕ),
  let g := inducedMap f iota W
  IsPsiQuadraticLike f iota U V W A B →
  IsPrimePrimitiveReturn g A B R S P →
  PeriodicallyRepelling g A →
  IsParabolicallyBounded g A R P b q →
  b < q →
  (selectedPredecessor g A R P b ∩ HubbardCarrierCandidate g A R P).Nonempty →
  ∃ i : Fin P, (smallJulia g R P i.val ∩ selectedPredecessor g A R P b).Nonempty
```

## Evidence

### Source convention and definition-by-definition correspondence

Read the independent [referee of PR #341](https://github.com/dovvnloading/loops-research-archive/pull/341#issuecomment-7298784533) first. References to KKL below are to Kahn–Kapiamba–Lyubich, [MLC for parabolically bounded primitive renormalization, arXiv:2606.27272v1](https://arxiv.org/abs/2606.27272v1), sections 2.1, 2.3–2.5, 3.1–3.2 and line 1598. Locked line numbers are recorded by [the predecessor note](../../research/mlc_unified/kkl_stationary_n2_selected_predecessor_endpoint.md#2-source-lock), L56–124, and [the graph-naturality note](../../research/mlc_unified/pql_iterate_filled_graph_naturality.md#2-source-locks-and-convention). The locked TeX itself is not in the tracked tree; I consulted those citations and the publicly readable [paper text](https://www.researchgate.net/publication/408106013_MLC_for_parabolically_bounded_primitive_renormalization), not a rehashed local source file. Here “actual” means defined by complex-plane data and standard mathematical operations; it does not assert a kernel proof of every classical identification.

| Lean definition | Source lines and precise correspondence | Actual object / boundary |
|---|---|---|
| `IsConformalDisk` | KKL 439–461 (§2.1): open disk with a biholomorphic coordinate from the unit disk; holomorphic bijection and nonzero derivative | Actual conformal disk in a plane chart, not an arbitrary topological type |
| `IsJordanDisk` | KKL §2.1 immediately before the psi-ql definition: Jordan disks; image of unit disk under a plane homeomorphism | Actual Jordan domain via the planar Schoenflies characterization |
| `IsDoubleBranchedCover` | KKL §2.1, 439–461: holomorphic degree two; compact relative preimage of every compact target subset; one critical point, one point over critical value, exactly two distinct points over every other target value | Actual proper holomorphic double branched cover, not merely a fiber-count surrogate: open disks, holomorphy, properness and branch conditions all occur |
| `IsQuadraticLike` | KKL §2.1: relatively compact Jordan source disk inside target disk, actual degree-two map | Actual analytic restriction |
| `filledJulia` | KKL §2.1: nonescaping set, all n≥0 in source | Actual K for the restriction, using Mathlib iterates |
| `inducedMap` | KKL 451–457, Theorem 2.1: g=f∘iota⁻¹ on embedded neighborhood | Actual map; choice is uniquely determined where iota is bijective; the total-extension value outside its domain is unused |
| `IsPsiQuadraticLike` | KKL 439–461 and Kahn math/0609045 psiql2.tex 20–41, 60–77, 155–178: disks U,V, proper degree-two f, immersion iota, full compact connected K and pulled K', iota⁻¹K=f⁻¹K relative to U, and the same-filled embedded QL restriction A,B with W in U mapping bijectively to A | Actual planar-coordinate pair with a same-filled restriction, using the existence of that restriction from KKL Thm 2.1; not a free K or map on K. Full equivalence of the coordinate presentation with the abstract conformal-disk category is not machine-certified here |
| `criticalPoint` | KKL §2.1 and 478–490: unique critical point, contained in critical return set | Actual unique point under cover condition |
| `IsRenormalizationReturn` | KKL 478–490 (§2.3): period P>1 restriction of g^P to R→S with all intervening iterates defined, proper degree two and connected nonescaping set containing the critical point | Actual QL return restriction (not the separate ambient localized psi-ql renormalization surface, not needed for this physical row) |
| `smallJulia` | KKL 478–487: K_i=g^i(K_0) for i=0,...,P-1 | Actual little filled Julia continua |
| `primitiveCycle` | KKL 478–487: union over Fin P | Actual physical cycle |
| `IsPrimePrimitiveReturn` | KKL 478–490: no shorter renormalization, pairwise-disjoint full cycle | Actual prime/primitive restriction conditions; independence of choice of allowed return disks uses source uniqueness of the prime critical set |
| `PeriodicallyRepelling` | KKL §2.1, after 451–461: every finite periodic cycle in K is repelling | Actual complex multiplier norm >1 at each periodic point, including all positive return multiples |
| `alphaFixedPoint` | KKL 497–504: unique disconnecting fixed point alpha_F (the other fixed point beta_F does not disconnect K) | Actual unique point in the source class |
| `limb` | KKL 497–504: component of K minus alpha_F containing critical point for j=0, and its j-th critical orbit point for j<q with rotation 1/q | Actual connected component of the physical punctured continuum, no label-to-set parameter |
| `IsExteriorChart` | KKL §2.4 circular order of limbs; §2.5, 542–543 rational lamination; November 26 audit §3 | Concrete conformal coordinate of complement with infinity preserved; a radial chart for a QL continuum is not asserted to conjugate the external dynamics to doubling |
| `angleDirection` | KKL 497–504 circular orientation, with angles in turns | Actual unit direction exp(2πit) |
| `externalRay` | same lines and November 26 audit §3, L51–57 | Actual radial ray in the exterior coordinate; correspondence of the ray access with the transported straightened rational ray is not certified in Lean |
| `RayLandsAt` | same rational-cut convention: closure of exterior ray intersects K in exactly its landing point | Actual boundary-accumulation test |
| `closedSector` | KKL 497–504: positive circular sectors around alpha | Actual closure of angular exterior wedge |
| `IsRotationOne` | KKL 497–504: q≥2, punctured-limb partition, critical limb surjects to K, other limbs advance by one; circular ordering of limbs certified by q ordered rays landing at alpha and sector containments | Concrete geometric realization of rotation 1/q, not mere dynamic relabelling. Equivalence of the ordered exterior-ray sector witness with the source's cyclic ordering in every psi-ql coordinate has not been independently proved or machine-checked |
| `IsParabolicallyBounded` | KKL 661–667, §3.1: b≥1, rotation 1/q, at most b cycle components in each limb, critical-limb members map into union of limbs with signed indices of magnitude ≤b (mod q) | Explicit three source conditions; exact to the extent the rotation/limb characterization is exact |
| `HasFiniteOrbit` | November 26 audit §3, L47–57: periodic or preperiodic points, the rational-ray landing points in the straightened repelling class | Actual finite orbit relation on K |
| `RayCutSeparates` | November 26 audit §3, L51–57, Kiwi Cor. 2.18: distinct exterior rays with common finite-orbit landing point, points off the cut on different plane components | Concrete geometric cut, no chosen quotient or relation; exact rational-cut interpretation in straightened polynomial coordinates, with access-transport identification not formalized |
| `leastPhysicalCarrier` | November 26 audit §2, L35–43: intersection of all compact connected subsets of K containing the cycle | Actual minimal compact physical hull in that audit's class |
| `HubbardCarrierCandidate` | KKL 514–529 LC smallest connected subset of K containing the cycle; KKL 542–543 non-LC lift of the rational-lamination model. November 26 audit §5, L89–96: T*=p⁻¹(p(S)) for least compact carrier S. The non-LC formula saturates S by the concrete nonseparation relation, using actual plane cuts | **Exact LC hull by definition; specific rational-cut full-lift candidate in non-LC, not identified with KKL's named original T**. See boundary below |
| `selectedSmallJulia` | predecessor note L155–187 and L216–253, Lemmas 2.1–2.2, (2.6), (2.8): Q_0=K_0; Q_(n+1)=critical-limb inverse of Q_n | Actual restricted physical preimage (the source branch is unique on the critical limb), every n |
| `selectedPredecessor` | predecessor note L117–124, L151–153, L218–263, (2.9)–(2.10): L_0^0=T∩critical limb; for n≥1 take the entire connected component in K∩g⁻¹(L_0^(n−1)) containing Q_n | Exact component selection operation for its input carrier: union of the components containing a point of connected Q_n is the unique selected component. Non-LC identification inherits the candidate-carrier gap; no claim that printed undefined K_0^0 is source-identified |
| `Statement` | predecessor note L13–56 (1.2), L417–469 (4.1), L518–562 (LC theorem), L759–807 (model vs physical residue), L1172–1182 q>b | Exact implication and period/depth index ranges over the defined geometry; not yet exact over the original non-LC carrier |

The theorem `statement_def` repeats the entire outer body of `Statement` definitionally; all auxiliary symbols are transparent definitions. No separate hypothesis of full-lift equality, geometric correspondence, LC, or the incidence itself is present. In particular all the physical sets are computed from f, iota and genuine domains, not from arbitrary predicates or arbitrary cycle/chain records.

### Existing formalization

Inspected the stationary carrier/model and actual-quadratic files, including `LeastSaturatedCarrier.lean`, `StationaryGeometricFibers.lean`, `StationaryFiberDynamics.lean`, `StationaryLightModel.lean`, `StationaryCanonicalLift.lean` family via the tracked-tree audit, `QuadraticEscape.lean` and `QuadraticEscapeFullness.lean`. The abstract carrier and quotient lemmas do not define the native KKL carrier or analytic psi-ql map; `QuadraticEscape.orbit` is an actual polynomial orbit but not a general QL restriction. No existing repository definition of the needed native objects was found and none of those model definitions is imported here. The module uses Mathlib's actual complex derivative, topology, iterates, connectedComponentIn, compactness, preimages, images and intersections.

### Verification

Local environment has Python but no Lean, Lake, or gh and cannot resolve github.com for git clone. The GitHub connector was used to commit one definition at a time. The existing `cmd_lean_add` algorithm in code/contribute.py L747–825 was read; because a local checkout is unavailable the three registration edits are applied through the connector with that algorithm (route METADATA). This is not a claim that the Python command was executed locally. The included `check_registration.py` is an intake diagnostic: it invokes the actual `python code/contribute.py lean-add` command from the checkout and requires byte-for-byte idempotence of the three registered files and NOTE.md. It restores any unexpected changes and fails rather than accepting a different registration. Kernel and intake CI are the compilation/check authority. No local RESULT: PASS is asserted.

## Dependencies

Ledger dependencies, unchanged: KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN, KKL_NATIVE_TERMINAL_HUBBARD_TREE, KKL_STATIONARY_LC_TERMINAL_SHEET_MCI, KKL_STATIONARY_MODEL_TERMINAL_SHEET_INCIDENCE, KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT (open). The last row is background, not a hypothesis of this proposition. For mathematical interpretations of the definitions see KKL Thm 2.1 and §§2.1, 2.3–2.5, 3.1–3.2; predecessor Lemmas 2.1–2.2; [Kiwi model audit](../../research/mlc_unified/kkl_stationary_n2_kiwi_model_identification_audit_20260727.md), L43–52, L97–121; and [November 26 predecessor-lift audit](../../research/independent_audits/stationary_nonlc_predecessor_lift_20261126/NOTE.md), §§2–5, §8, in particular L170–174. These are citations, not unproved Lean fields.

## Boundary

**Keep the ledger row open.** This packet does not prove MCI or any other open obligation. The non-LC source object is the decisive exactness gap: the source instructs lifting its combinatorial objects, but does not spell out the extension of the rational lamination, the independently specified geometric model renormalization marks, or whether the original physical T is exactly the full inverse of the model hull. The predecessor note L1046–1075 and November 26 audit L170–174 explicitly retain this identification. The latter gives a concrete rational-cut quotient and both S and T*, but does not identify an independently preassigned KKL carrier. I selected its full-lift construction rather than silently applying the LC least-hull definition to non-LC maps. The actual exterior-ray access transport and rotation-order witness likewise have not been certified for every conformal-coordinate representative. Thus the current `Statement` is a native planar **candidate**, not a claim that the requested exact global pin is complete. A proof of this candidate would not alone prove the exact row until that carrier/coordinate identification is supplied. This is not a model-lift assumption in the proposition; it is a disclosed source-definition deficiency. The code does not introduce an unrestricted T, quotient map, or assumption of the missing identification. The intended complete horizon is b+2, but no proof-used collar/access, wave, or separator object belongs in this proposition.

No ledger.json, status record, protected file, workflow, or proof of MLC is changed. Mechanical compilation and definition unfolding do not establish semantic identity with the unresolved source convention.

## Attribution

Kahn, Kapiamba and Lyubich (arXiv:2606.27272v1), Kahn (math/0609045), Kiwi (Adv. Math. 184 (2004), especially Corollary 2.18, Proposition 4.2 and Theorem 5.12), the repository's July 27 predecessor and Kiwi audits, the November 26 physical predecessor-lift audit, and the independent referee on #341. GPT-6.2 drafted the Lean definitions and source correspondence. No independent human review.
