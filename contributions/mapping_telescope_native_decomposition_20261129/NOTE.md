---
ledger: MAPPING_TELESCOPE
result: partial
ai: OpenAI GPT-6.2
human_review: none
---

<a id="mapping-telescope-native-decomposition-20261129"></a>

# Discharge the native basin part of the cyclic telescope

## Claim

For a literal virtual Julia-carrier cycle in the sense of Dudko's
Interpolation Problem 4.4, the basin premise (S2) of the merged physical
telescope theorem #154 follows from the source critical mark and the
imported Fatou basin theorem. In fact, no positive physical return
iterate has a finite attracting or parabolic periodic cycle. This
requires neither saturation, compact containment, nor native relative
cover realization.

The remaining sufficient native parts are:

* **MAPPING_TELESCOPE_NATIVE_SATURATION** (S1): nondegenerate full
  carriers, actual selected connected inverse components, image
  equalities, and actual analytic fiber multiplicities with exactly
  one quadratic stage;
* **MAPPING_TELESCOPE_NATIVE_MARKING** (S3): separated closed marked
  complements, forward closure, inclusion of all actual critical
  values, authorized neighborhoods and the specified complement
  components and basepoint connectors;
* **MAPPING_TELESCOPE_NATIVE_PERIPHERAL_PHASE** (S4): identification of
  the specified connected covers with the physical peripheral
  subgroups, compatible one-sheeted individual reference annuli and
  the complete prescribed based-path phase comparisons.

These are separate sufficient input properties, not an iff
characterization of the ledger row. In particular S4 does not assert
a global lifted stage map or a compatible nested cyclic Jordan
system, and S1 and S3 assert neither. The stronger reference-annulus
form of S4 includes a precise check of the prescribed connectors:
one must not replace native phase labels with newly convenient ones.

## Evidence

### 1. Source-critical mark, independent of the other three parts

Dudko, *On the MLC Conjecture and the Renormalization Theory in Complex
Dynamics*, [arXiv:2512.24171v1](https://arxiv.org/abs/2512.24171v1),
§4.5, Interpolation Problem 4.4 and the following virtual-Julia-set
paragraph, specifies the connected hulls in the Julia set with a
critical-orbit segment retained through the designated first returns.
The archive's
[virtual Cantor pullback construction](../../research/mlc_unified/virtual_cantor_pullback_compactification.md#3-analytic-datum)
explicitly distinguishes the literal Julia-hull setting from a
construction merely in the filled set.

Write f(z)=z²+c and K for its actual bounded-orbit filled set, as
represented by quadraticFilled c in the archive's escape-function
formalization. If a single mark f^k(0) lies on J=∂K, then 0 lies on
J. Indeed f^n is continuous and open, and K is completely invariant.
Its interior is completely invariant too: the inverse image of
int K is open and contained in K; the image of int K is likewise
open and contained in K. Closedness of K then gives complete
invariance of its boundary.

Consequently no point in int K can visit 0 in any nonnegative
number of iterates. The actual derivative product criterion gives
(f^n)'(z) ≠ 0 for every z in int K. This statement is not inferred
from the desired telescope or from local connectivity.

Now invoke the already imported
FATOU_PARABOLIC_BASIN_CRITICAL_CYCLE, source-locked in
[source_ledger.md, side-research source addendum](../../research/mlc_unified/source_ledger.md#side-research-source-addendum):
Lukas Geyer, *Complex Dynamics* course notes,
[Corollaries 11.6 and 11.8](https://www.math.montana.edu/geyer/2016-fall-m597/materials/s2016-complex-dynamics-notes.pdf).
A finite attracting or parabolic periodic cycle of a polynomial has
an immediate basin cycle containing a finite critical point. Every
point in an immediate finite basin has a bounded forward orbit and
the basin is open, so that critical point belongs to int K. This
contradicts the preceding conclusion for n=1.

For any m>0, an attracting or parabolic periodic point of f^m
would also give a finite attracting or parabolic periodic point
of f, by taking the actual period mk and the same multiplier.
For a polynomial of degree at least two no positive iterate is
locally the identity, so the root-of-unity multiplier case is the
parabolic case. This rules out all such finite cycles, not just
ones whose periodic points lie in a particular carrier H_0.
Therefore the basin-inclusion condition (S2) of #154 is satisfied.

This proof is in TelescopeNativeBasin.lean:
orbit_filled_mem_iff, orbit_interior_mem_iff, orbit_julia_mem_iff,
marked_julia_no_interior_return_critical,
marked_julia_no_attracting_or_parabolic, and native_s2. In particular
the last two theorems only need the literal Julia critical mark
and the explicit imported FatouBasinCriticalCycle proposition.
No S1, S3, S4, Jordan collar or puzzle selector is a premise.
This is a universal statement at all positive clocks, not just a
stationary or length-one result.

### 2. Native records and the exact open inputs

TelescopeNativeParts.lean retains actual plane sets, actual
QuadraticEscape.orbit clocks, selected anchors, declared degrees,
closed obstacle data, localization domains, based complement
domains and their specified fundamental-group subgroups. The
marked path pairs incMarks and retMarks stand for the *whole*
independently prescribed component and deck-phase route. The
theorems quantify over every such set of pairs, not just a
selected finite sublist. Endpoints of these paths in the
specified connected covers are the actual sheet coordinates
given by covering path lifting.

The raw cycle record has no cyclic Jordan collars or global
stage lift. Its JuliaCycle fields describe the physical hulls of a
literal closed cycle. NativeS1, NativeS3 and NativeS4 are the
separate outstanding propositions about that record. For S3 the
plane excluded set is closed and adjoining infinity makes the
closed marked set on the sphere compact; infinity is fixed and
its critical value is excluded from every base. S4 specifies the
image of the actual peripheral annulus fundamental group, not
a winding-number surrogate for the ambient subgroup. It also
requires the source and target reference sheet sections and
their based connectors to agree under the physical inclusion
and polynomial at the source reference basepoint. Its individual
path tests compare actual path lifts with the independently
specified endpoint sheets; these tests require no single global
map, no cyclic nesting and no assertion of proper degree two.

The finite cycle uses Fin length with successor taken modulo
length, so the first and last target cover and chart are the
same data. NativeS2 is proved for every such record by
native_cycle_s2. The model of a stage in this module is the actual
complex polynomial and actual topological covering, not a finite
transition graph, formal label system, or unrelated model disk.

### 3. Precise interface to the accepted written construction

The merged #154
[physical cyclic theorem](../../research/independent_audits/h1_mapping_telescope_20261126/NOTE.md)
is a **written** theorem, not a Lean declaration. The proof
parameter WrittenPhysicalConstruction in TelescopeNativeAssembly.lean
records the concrete unmarked geometric interface consumed from
that theorem, the closed PLANAR_CRITICAL_SPINE_TELESCOPE_COMPILER
and the closed QL_RETURN_FACTORIZATION. Its justification is as
follows; the parameter does not postulate the source-facing
existence of any of S1, S3 or S4.

1. Under S1, #154 Lemma 2.1 gives the saturated full return.
   With S2 the polynomial-like recognition argument in that lemma
   applies. Its analytic recognition input is Blokh–Oversteegen–
   Ptacek–Timorin, *Quadratic-like dynamics of cubic polynomials*,
   [arXiv:1305.5799v3](https://arxiv.org/pdf/1305.5799v3),
   Theorem B, pp. 17–18. This is the previously proved physical
   result expressly used here, not a newly assumed native theorem.
2. In #154 Lemma 2.2 restrict each authorized neighborhood further
   to its intersection with both individual peripheral reference
   disks. This remains an open neighborhood of H_j. The lemma
   gives the cyclic bounded Jordan source and target disks A_j,B_j
   with H_j⊂A_j, closure A_j⊂B_j, exact selected pullbacks and
   inverse-core identities, closure B_j inside the authorized
   neighborhood and disjoint from the excluded set. The target
   disk at the end is the same B_0. The proper stage maps have
   exactly the degrees d_j. Neither K nor H_j has been assumed to
   have interior.
3. The peripheral identifications in S4 are those of #154 §3.
   Choose the covers with their declared subgroup and reference
   section, not arbitrary newly based copies. The section on a
   reference annulus restricts to the distinguished small collar.
   A path inside the connected reference annulus connects the
   prescribed source basepoint to that collar. Its lift starts on
   the prescribed reference sheet. Under inclusion or polynomial
   image this path lies in the corresponding target reference
   annulus, by inc_local/ret_local. The reference basepoint checks
   inc_base and ret_base identify the endpoints of the prescribed
   connectors with that same reference sheet. Thus the based maps
   from #154 §3, with this change of basepoint, are maps between the
   specified covers; their physical projections are respectively
   identity and P_j. Equivalently use #154 equation (3.1) and the
   proved RELATIVE_COVER_LIFT criterion after the indicated
   basepoint transports. This uses the unmarked peripheral
   construction, not the asserted validity of the whole set of
   marked path pairs.
4. #154 §4 and the planar compiler give the selected connected
   return domain U compactly inside B_0, its actual physical
   route and a degree-two polynomial-like restriction of f^S.
   The initial lift of the unique critical point lies in H_0.
   The closed QL_RETURN_FACTORIZATION result applied to this
   actual restriction gives the consecutive selected proper
   preimage components, with one quadratic factor and the
   others conformal. Cutting at that factor gives clocks a,b
   with S=a+1+b, an actual startCritical x in H_0 with f^a(x)=0,
   the suffix component of (f^b)^(-1)(B_0) through c, the
   quadratic pullback component through 0, and the prefix
   component through x. The prefix and suffix are injective
   there. These are precisely the fields of PhysicalCollars.
   The full_route field is the selected planar route from
   §4 and Proposition 11.1, at the actual summed clocks.

The previously proved written geometry thus supplies the
PhysicalCollars interface for S1,S2,S3 and the peripheral
cover data. It does not use the NativeS4 tests on the complete
declared mark pairs. It does not supply the analytic endpoint
multiplicity equation or the marked phase-preservation equations
as fields of PhysicalCollars.

For clarity about proof trust: neither BOPT's analytic theorem
nor the full written #154 proof is formalized in the archive.
WrittenPhysicalConstruction is an explicit theorem parameter
with the above written discharge, not a Lean foundational
declaration or an additional claimed kernel theorem. The
imported Fatou theorem is likewise a named theorem parameter.
The proofs below are kernel checked with those two precise
written inputs exposed. Only the former is needed for the
geometric assembly, and only the latter for the proved S2 part.

### 4. Lean assembly, retention and embedded filled sheets

The theorem native_carrier_route derives transport for every
consecutive segment directly from the actual image equalities
in NativeS1, including the last stage where the index wraps
to the first carrier. Hence the critical lift in H_0 has its
propagated values in the corresponding H_j⊂A_j at every
stage, and f^b(c) belongs to the first target. This is a derived
condition, not an assumed field of PhysicalCollars.

The archived selected_saturated_return_full_degree (#208,
TelescopeCollarRecognition) applied to the actual critical
factorization then proves physical_endpoint_degree: U is the
anchored full component of the return preimage, maps onto the
whole B_0, pulls back every compact subset of B_0 to a compact
subset of U, and the sum of actual analytic orders over every
fiber is two. This last statement includes the critical value,
not only regular fibers.

The theorem phase_test_preserved uses covering lift uniqueness
on actual paths to obtain equality of the given marked
endpoints for the entire incMarks and retMarks sets.
reference_lift_agrees uses uniqueness on each connected
reference annulus to identify the based lifted maps with the
physical inclusion and return on the selected reference
sheets. Thus the specified labels are retained, rather than
discarded in favor of a newly chosen phase. These give
mapping_telescope_of_four and mapping_telescope_native_decomposition.

TelescopeNativeFilledCores.lean makes the filling construction
explicit. The filled sheet has underlying set the old cover
disjoint union the deleted physical carrier. The reference disk
maps to the carrier on H, and to the chosen old sheet on its
complement. The topology is the final topology for the old cover
and this disk map. In particular no unrelated deck sheets are
identified. The physical projection is continuous and restricts
to the identity on the disk chart. This proves that the disk
map is a topological embedding, and its restriction to any
compact closed Jordan core is an embedding with compact image.
The actual lifted stage maps extend continuously over the
filled carrier and agree, in these charts, with identity and
the physical polynomial. The analytic interpretation is the
one of #154 §3: holomorphic on the selected cover charts and
the actual polynomial charts on the filled disks. Ordinary
closure embeddings, not just prime-end extensions, are obtained.

The final theorem mapping_telescope_filled_decomposition
assembles the selected filled sheets, embedded compact cores,
actual critical-value route, complete declared phase pairs,
and proper degree-two physical endpoint from the three named
remaining conditions, the imported Fatou theorem, and the
previously proved written physical interface. In particular
NativeS2 is no longer an open input.

### 5. Why the proposed puzzle-core shortcut is not assumed

A nested sequence of ordinary Yoccoz pieces may share landing
vertices. Compact containment of the *authorized native
virtual* pieces would additionally require identification of
their actual source return bases and the permitted obstacle
localization. The still-open VIRTUAL_SCALE_TO_PUZZLE_SELECTOR
cannot be imported as an established fact. The basin proof
above has no such dependency. The closing collar in this
sufficient reduction is obtained by the written saturated
physical theorem #154, not the stronger interior premise of
compactly_contained_one_critical_return in #215.

## Dependencies

* FATOU_PARABOLIC_BASIN_CRITICAL_CYCLE (imported).
* PLANAR_CRITICAL_SPINE_TELESCOPE_COMPILER, QL_RETURN_FACTORIZATION,
  RELATIVE_COVER_LIFT, STAGE_FORWARD_CLOSURE (proved).
* The merged physical subcase #154 (written, with its cited
  analytic recognition theorem); the actual component and
  ramification/collar results #186 and #208; the existing
  StationaryFiberDynamics escape-function filled-set theorem
  and TelescopeConformalInverse derivative criterion.
* Lean/Mathlib actual topology, fundamental groups, covering
  uniqueness, analytic order and the standard kernel
  foundations. No new trust declarations.

## Boundary

The ledger statement itself is **not closed**. The three
native assertions S1, S3, and S4 still need to be established
for arbitrary actual source-authorized virtual stage cycles.
This includes the actual native localization and specified
complete path-route identification where those are not yet
provided by the virtual source. The formal record does not
prove that the source provides such data or that any
nonordinary virtual block realizes S1, S3 and S4. The S2
proof applies independently to every literal Julia hull
with the required critical-orbit mark, even before such
identification. It makes no claim about nonliteral virtual
constructions in a filled set with Fatou interiors and
without that source mark.

This is a sufficient native decomposition through the
accepted physical theorem, not a necessity claim or a
stand-in model equivalence. No obstacle synchronization,
monodromy enumeration or critical-crossing classification is
used. No protected prime-end, infinite-horizon, all-depth
assembly, uniform modulus, or MLC conclusion is asserted.

The mathematical result discharges S2. The suggested
maintainer action is to record that partial result and the
three sufficient remaining input properties after review,
not to promote MAPPING_TELESCOPE to proved. The ledger and
workflows are unchanged.

## Verification and attribution

The local environment does not have Lean/Lake or usable
repository cloning; source registration was made with the
same index and target convention as contribute.py lean-add.
The existing GitHub Actions contribution intake and weighted
Lean kernel build/transitive audit are the verification
mechanism. The first basin checkpoint
34d4470605f43ca8ba5afdfcb47c99f3e09290c2 passed its weighted
build (9436 jobs) and the audit of 380 modules/9678 declarations:
[run 46236522148](https://github.com/dovvnloading/loops-research-archive/actions/runs/46236522148).
The later assembly and filled-sheet proofs are checked by
the same workflows on this PR, not claimed as locally run.
The exact-head final CI results are recorded in the PR
handover comment.

Attribution: Dudko's source category; the imported Fatou
basin theorem; the physical telescope #154, actual saturated
component/degree results #186 and #208, earlier collar and
conformal inverse results #215/#219/#223/#226, and #320's
source-boundary diagnosis. #293's separate dead route is not
reopened. No human review has yet taken place.
