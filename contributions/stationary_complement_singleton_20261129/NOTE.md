---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-complement-singleton-20261129"></a>

# Relative prime-end singleton at the fixed cutpoint

## Claim

For the **strict-prefix** COMPLEMENT row, \(1\le n<H\), use the same
actual projected endpoint footprints \(J_k\) as #316. We prove
\(a\in J_n\Rightarrow J_n=\{a\}\) in Lean, with the standard source
interfaces for actual ambient prime-end caps, relative null crosscut
chains, Kiwi's ambient geometric fibers and the classical planar
point-separation theorem made explicit. Therefore the disjoint
cutpoint-only class (all \(J_k\) contact \(D\), but \(a\in J_n\)) is
empty. This is a case decomposition of COMPLEMENT, not an assertion
that all cutpoint records or all missed contacts are impossible.

## Evidence

### Kernel strategy

Work on the physical sphere with the actual full filled continuum
\(X\), its fixed point \(a\), and the actual native carrier \(T\subset X\).
The relative prime end is represented by genuine closed null
crosscuts \(C_m\) and their actual bounded shadow components
\(S_m\subset (T\cup C_m)^c\). The impression is the intersection of
the physical closures of \(S_m\). On the ambient exterior \(X^c\),
use its actual conformal coordinate in the disk, with compact
coordinate closure. The inverse-coordinate caps at a coordinate
\(\theta\) form nested connected subsets of \(X^c\); their physical
impression is the intersection of their closures. The imported
Kiwi ambient finite-orbit theorem makes an ambient impression
containing \(a\) trivial. The relative impression is not an input.

The new Lean module StationaryRelativeCutpoint.lean formalizes the
following argument, using actual sets, not a symbolic marking model.

1. If \(a\) lies in the relative impression, every relative shadow
contains exterior points of \(X\) arbitrarily close to \(a\) because
\(X\) has empty interior. For each depth \(m\) take those points in
\(S_m\) within physical radius \(r_m\downarrow0\). Their coordinate
images have nested nonempty compact closures in the closed ambient
coordinate disk. Choose a common coordinate cluster \(\theta\).
At every coordinate cap scale and every relative shadow depth
there is one physical point in both. Also \(a\) belongs to the
ambient cap impression at \(\theta\). This is common_ambient_cap.
2. The ambient impression is \(\{a\}\). Compactness of the sphere
then confines a sufficiently late ambient cap to any prescribed
small physical ball about \(a\). This connected cap meets every
relative shadow and has a point outside the carrier \(T\), hence
outside some sufficiently late relative shadow. If the cap missed
a later \(C_m\), it would be connected in the complement of
\(T\cup C_m\), meet the actual component \(S_m\), and consequently
lie in \(S_m\), a contradiction. Thus all sufficiently late
relative crosscuts meet the small cap. Their diameters tend to
zero, so the entire relative crosscuts converge physically to \(a\).
This is relative_cuts_shrink_at_ambient_singleton; it proves the
principal-point step without presupposing it, and uses no Fatou
radial-limit or analytic-boundary-uniqueness argument.
3. The actual \(T\) has arbitrarily small compact connected
relative neighborhoods of \(a\) when \(a\in T\).
The imported singleton-fiber monotone model and its locally
connected target give compact connected neighborhoods of the
model point inside the complement of the image of the physical
outside neighborhood. Lift these neighborhoods and intersect
with the actual \(T\). Hereditary unicoherence makes the
intersection connected. The proof and its ambient subtype
transport are in singleton_fiber_small_carrier_neighborhood and
native_small_carrier_neighborhoods.
4. Choose a small open disk \(O\) about \(a\), not containing infinity,
and a closed connected neighborhood \(B\subset T\cap O\) containing
\(T\cap N\) for an open \(N\ni a\). The preceding cut-shrinking
theorem gives a crosscut \(C_m\subset O\cap N\). Thus
\(T\cap(B\cup C_m)=B\) is connected. The complement of \(O\) is
connected. Any point outside \(O\) in the relative shadow is in
the component of infinity in each of the complements of \(T\)
and \(B\cup C_m\) separately. Classical planar Janiszewski point
separation therefore puts it in the component of infinity of
\((T\cup B\cup C_m)^c=(T\cup C_m)^c\), contradiction. This
is small_crosscut_confines_shadow. Consequently the entire
relative impression lies in every small closed physical ball
about \(a\), and equals \(\{a\}\) by relative_impression_singleton.
5. The actual terminal proper covering maps the specified deep
inner end to an inner end of the base carrier complement.
In the physical sphere chart \(j\), for each shadow of its actual
prime end, some sufficiently short terminal image tail lies
in that shadow. Continuity then puts the image of the entire
terminal cluster footprint \(J_n\) inside the relative impression.
Injectivity of the chart gives \(a\in J_n\Rightarrow J_n=\{a\}\)
in native_terminal_hsingle. This proof does not take hsingle as
an argument. The theorem native_cutpoint_only_empty invokes it
directly and obtains the contradiction at \(k=n\), since
\(a\notin D\).

### Native source substitution

The analytic objects are the same as [#316](../stationary_proof_used_parent_induction_20261129/NOTE.md):
KKL's actual compact filled continuum and native Hubbard carrier,
the mixed projections of the supplied proper path and the
specified actual inner ideal end of the native annular complement.
Embed the base conformal disk in the sphere. The full carrier and
filled continuum have empty-interior filled ambient continuum by
PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR and
TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS. The ambient exterior
uniformization gives its actual prime-end disk; its inverse
coordinate caps are connected because disk-ball intersections are
convex. The relative prime end has a genuine defining null
crosscut chain; closed crosscut arcs are connected with endpoints
on \(T\), the open shadows are the actual components not containing
infinity, nested, and their impression lies in \(T\).
These are the ordinary defining properties of prime ends
(Pommerenke, Boundary Behaviour of Conformal Maps, Ch. 2;
see also Rempe, On prime ends and local connectivity, Bull. LMS
40 (2008), 817–826, §3). They are the ActualShadowChain fields,
not assumed singleton conclusions. The terminal covering
preserves the inner ideal end as in #316; its image path
eventually lies in every shadow, which supplies the explicit
hcofinal input to the Lean theorem. No actual occurrence is
constructed or selected by this argument.

For the ambient geometry, transport the imported
KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY along the
same-filled restriction and Douady–Hubbard straightening.
Kiwi, Adv. Math. 184 (2004), 207–267, Cor. 3.14(2),
Prop. 4.2 and Thm. 5.12 give the ambient impression-fiber
identification: each impression at a boundary coordinate
lies in one geometric fiber. If an interior coordinate cap
impression contained \(a\in X\), continuity of the inverse
interior chart would put \(a\in X^c\), impossible. At a boundary
coordinate the geometric fiber through \(a\) is a singleton
by the imported finite-orbit theorem. The Lean theorem
ambient_singletons_from_fiber_theorem derives exactly the
ambient singleton field from this input. This concerns the
larger exterior, not the relative prime end in \(T^c\).
Straightening is a homeomorphism near the filled continuum;
it transports inner prime ends and physical impressions by
transporting their defining chains. The auxiliary quotient is
not identified with the source's unspecified KKL model lift.

Hereditary unicoherence of the actual filled continuum follows
from its empty interior and fullness by the classical
Janiszewski argument in the merged non-LC audit, §2.1:
any compact subset has connected complement, and a disconnected
intersection of two subcontinua would separate their union.
This supplies the compact intersection hypothesis of the local
neighborhood theorem. Classical **point-separation** Janiszewski
on the sphere supplies PlanarPointSeparation: for two closed
connected sets with connected intersection, points not separated
by either are not separated by their union. This is the general
classical plane-topology theorem used by the archive's
TREE_NERVE_FULLNESS source proof, not a new dynamical obligation.
See Kuratowski, Topology II, §61 I, Theorem 2, and
papers/paper3_protected_carriers/main_v2.tex, Janiszewski
preliminaries. The small-region property is supplied by small
round disks avoiding infinity. These general source/classical
interfaces are explicit Lean hypotheses; no new Lean axiom and
no hypothesis asserting the relative singleton or the
principal-point step are introduced.

### Difference from the archived intersection lemma

The [non-LC predecessor audit](../../research/independent_audits/stationary_nonlc_predecessor_lift_20261126/NOTE.md),
§4, already proves compact connected bridges in intersections
with physical limbs. We do **not** claim that observation as a
new solved disconnected-root case here. The compact relative
neighborhood construction at a singleton fiber is an application
of that continuum technique, but the new theorem concerns an
independently supplied **actual prime-end shadow chain** of the
carrier complement, proves physical shrinkage of its defining
crosscuts from ambient coordinate caps, and then proves the
relative impression and actual terminal footprint singleton.
The archived physical intersection lemma says none of these
prime-end assertions. Unlike #321, the relative singleton
implication is a kernel theorem, not a condition of the final
case proof supplied by a written analytic uniqueness argument.

### Exact disjoint decomposition

At \(1\le n<H\), test a missed contact first:
M = some \(J_k\cap D=\varnothing\).
Then C = no miss and \(a\in J_n\).
Then R = no miss, no cutpoint, disconnected \(T\cap D\)
and \(J_n\cap Q_0=\varnothing\).
These are disjoint and exhaust the original COMPLEMENT class.
The theorem strict_prefix_complement_from_remaining invokes
native_cutpoint_only_empty and requires only M and R.
The source-facing strict_prefix_complement_from_kiwi theorem goes
one level further: NativeCarrierEndInputs.geometry constructs the
relative geometry record from the primitive native quotient, ambient
impression-fiber containment, and crosscut data, discharging both
small carrier neighborhoods and ambient singleton impressions inside
Lean. native_terminal_hsingle_from_kiwi invokes this construction and
the full relative singleton deduction. The final source-facing
assembly therefore does not accept hsingle, a principal-point
hypothesis, or a small-relative-neighborhood consequence as input.
Both remaining classes retain the same original native
restriction quantifier and actual-component conclusion.
All cutpoint records in M remain in M; no statement about their
nonexistence is claimed.

Local Lean/networked checkout unavailable; existing repository
CI is the build and transitive dependency audit.

## Dependencies

KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN,
KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN,
PQL_ITERATE_FILLED_GRAPH_NATURALITY,
KKL_NATIVE_TERMINAL_HUBBARD_TREE,
PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR,
TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS,
PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION,
DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING,
KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY,
TREE_NERVE_FULLNESS (classical separation source).
No open exact-model-lift or Wave occurrence is assumed.
Classical sphere topology and prime-end defining interfaces
are as detailed above.

## Boundary

Record only C as empty in the strict-prefix COMPLEMENT row;
M and R remain open. In particular the whole cutpoint disjunct
is not ruled out when there is also a missing contact.
The general Janiszewski and Kiwi source interfaces are not
themselves newly formalized classical theorems; the complete
relative singleton deduction and cutpoint-only exclusion are
kernel-checked from those independently justified native
inputs. The separate DEPTH_H row is not this packet's target.
No full PUS, incoming anchor, or MLC claim. No status record
or workflow changes.

## Attribution

KKL and Kahn's native setup, Kiwi's finite-orbit fiber theorem,
the merged #316, earlier #194, #212, #245 and the closing referee
comment of #321. The compact carrier technique comes from the
archived non-LC predecessor audit; the relative crosscut proof
replaces the analytic argument of #321. AI GPT-6.2; no human review.
