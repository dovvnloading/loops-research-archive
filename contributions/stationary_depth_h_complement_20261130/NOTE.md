---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_DEPTH_H_COMPLEMENT
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-depth-h-complement-20261130"></a>

# Exact terminal-depth cutpoint-only and disconnected-root-only implications

Ledger statement being addressed:

> In the original native stationary Kahn/KKL setting let H=b+2, L_0^0,...,L_0^H be the canonical Q_0-selected predecessor chain and w_H=(L_0^1,...,L_0^H) its ordered actual-component address. For an independently supplied depth-H proper restriction whose specified deep inner ideal endpoint follows the declared central small-Julia parent itinerary, let J_k be the physical cluster footprint of that endpoint under the actual mixed covering/immersion projection M_k, 0<=k<=H, M_0=I_H and M_H=P_H. Write D for the physical critical limb, a=alpha_F for the fixed cutpoint, T for the native Hubbard carrier and Q_0 for the actual central small-Julia continuum. For every such restriction at n=H with a in J_H, or J_k intersect D empty for some 0<=k<=H, or (T intersect D disconnected and J_H intersect Q_0 empty), prove that the entire deep footprint J_0 is contained in the canonical Q_0-selected component L_0^H and the restriction carries the actual-component address w_H=(L_0^1,...,L_0^H), with each entry equal to the whole canonical connected component at the corresponding positive depth.

## Claim

At the literal inclusive clock H=b+2, apply the merged unrestricted
relative-singleton and native-root results to the same independently
supplied actual proper restriction of the ledger. Test missed contacts
first. The remaining cutpoint-only and disconnected-root-only classes
are empty. Consequently each of their exact selection implications holds.
A Lean case assembly takes only the entire, unsplit missed-contact
selection statement at H as its remaining mathematical hypothesis.
This is a terminal-depth application of archived proofs, not a new proof
of those general results, nor a complete solution of the ledger row.

## Evidence

### 1. Exact source objects and horizon check

Use the actual filled set X, physical dividing fixed point a, native
carrier T, critical limb D (the whole punctured component containing
the critical point d), Q_0, and canonical L_j=L_0^j of the
[merged #316 packet](../stationary_proof_used_parent_induction_20261129/NOTE.md).
Use the actual covering and immersion maps M_k and the same nested
nonempty connected tail S of the specified deep inner end, with its
physical footprints J_k defined by endpointFootprint (M k) S.
The chart i includes X in the base surface; the sphere chart j is
injective and continuous on that surface. No model address replaces
the ordered whole-component address. ProperParentSelection and
DepthHComplement are the unchanged predicates of #316 and
[merged #326](../stationary_depth_h_20261129/NOTE.md).

The depth-H source check in #326 establishes explicitly that the native
proper terminal covering P_H carries the deep inner end to the base
inner ideal end of T, that the same compactness and filled-graph
identities of #316 apply at H, and that both canonical chain certificates
include the last arrow from H to H-1. In particular the image under
P_H of a cofinal tail lies eventually inside each defining shadow of
that very base prime end. This is the hcofinal input, not an assumption
about its landing or the desired selection. The ordinary null
crosscut chain, full carrier and ambient quotient data of
[merged #328](../stationary_complement_singleton_20261129/NOTE.md#native-source-substitution)
are properties of this base end and the ambient filled continuum.
Neither requires a further covering step nor an n<H inequality.
The source transport in #328 is unchanged: use the same-filled
restriction and straightening, the imported Kiwi complete singleton
fiber at the finite-orbit a, and classical planar separation and
relative prime-end geometry. In particular the relative impression
is not assumed to be a singleton. NativeCarrierEndInputs retains
exactly those already justified interfaces. No open exact model-lift
identification is used.

### 2. Terminal cutpoint-only implication

Let M mean that J_k intersect D is empty for at least one 0<=k<=H.
Let C mean not M and a in J_H. The previously compiled theorem
native_terminal_hsingle_from_kiwi in StationaryRelativeCutpoint
has no n or b parameter at all: it takes the terminal projection
P and cofinal tails of a genuine relative end. Set P=M_H.
Then a in J_H implies J_H={a} (in the physical chart).
Since D is a component of X minus {a}, a is not in D.
Thus the very index k=H witnesses M, contradicting not M.
The proof uses no step H+1. The new theorem
depth_H_cutpoint_only_selection makes that exact terminal substitution
and contradiction in Lean and concludes the original
ProperParentSelection, not a surrogate landing condition.
Cutpoint records with a miss remain in M.

### 3. Terminal disconnected-root-only implication

Let R mean not M, a not in J_H, T intersect D disconnected and
J_H intersect Q_0 empty. Use the already archived
[stationary non-LC predecessor audit, section 4, physical intersection lemma](../../research/independent_audits/stationary_nonlc_predecessor_lift_20261126/NOTE.md#4-component-transport-at-actual-roots):
for every physical subcontinuum U, its nonempty intersection with
a whole punctured limb is connected. Do not re-prove the bridge.
The source substitution in
[merged #337](../stationary_disconnected_root_only_20261129/NOTE.md#2-supply-those-hypotheses-for-the-very-objects-of-this-row)
applies to the actual native T, without any saturated-carrier
hypothesis. The auxiliary Kiwi quotient is a dendrite, hence locally
path connected; the singleton fiber of a transports D as an entire
punctured component. The archived hereditary-unicoherence interface
and path-connected model component are the inputs to
native_root_connected. Q_0 is nonempty and contained in T intersect D
by the two proved chain rows, so the whole L_0=T intersect D is
connected, not merely a selected subcomponent. This is independent
of n and all endpoint data. In particular
native_disconnected_root_only_empty has an arbitrary n parameter
and no strict-horizon condition. The new
depth_H_disconnected_root_only_selection applies that exact
theorem at n=b+2, rather than the strict-prefix wrapper.
The third conjunct of R contradicts root preconnectedness.
The nonempty Q_0 ensures that disconnectedness and failure of
preconnectedness agree for this root.

### 4. Three disjoint cases at H

In the exact terminal complement of PhysicalRootCase, test M first,
then C, then R. In the not-M branch every J_k contacts D, including
k=H; if also a is absent from J_H, the negation of PhysicalRootCase
forces both root disconnection and absence of terminal Q_0 contact.
The new theorem depth_H_complement_from_three has the three case
implications as hypotheses, each with the original whole-footprint
and ordered actual-component conclusion. The theorem
depth_H_complement_from_missed supplies the first two empty-class
implications internally from the same NativeCarrierEndInputs,
actual D and root carrier, and takes only DepthHMissedSelection.
The latter is exactly MissedContact at b+2 implies ProperParentSelection
at b+2, with no added premise on the missed-contact class.
The already merged depth_H_actual_word reads w_H from the same
common endpoint point, with equality of whole connected subsets.
In particular the containment at j=H is the entire J_0 in i '' L_H.

The single named unresolved statement in the terminal three-way
partition is:

> In the original native stationary Kahn/KKL setting with H=b+2 and the same canonical Q_0-selected predecessor chain, for every independently supplied depth-H proper restriction whose specified deep inner ideal endpoint follows the declared central small-Julia parent itinerary, with J_k intersect D empty for some 0<=k<=H, prove that the entire J_0 is contained in L_0^H and the restriction carries w_H=(L_0^1,...,L_0^H), each entry equal to the whole canonical connected component at its corresponding positive depth.

### 5. Referee and nonvacuity boundary

The strict-prefix case ordering is exactly the accepted
[#328 referee disposition](https://github.com/dovvnloading/loops-research-archive/pull/328#issuecomment-7253791324)
and root exclusion of
[#337](https://github.com/dovvnloading/loops-research-archive/pull/337#issuecomment-7254577302).
The terminal-row source is
[#326](https://github.com/dovvnloading/loops-research-archive/pull/326#issuecomment-7253424154).
The exact target title search found no earlier matching PR before this
draft. The broader predecessors #194, #212, #245, #316, #321, #326,
#328, #334, #337 and closed
[#338](https://github.com/dovvnloading/loops-research-archive/pull/338#issuecomment-7298552212)
were considered; #321's inclusive statement was not accepted on its
then-current multi-row target, and its cutpoint proof lacked the later
kernel relative-impression theorem of #328. No reliance on the
unmerged proofs of #321 or #338 is needed.

The #338 referee rejects splitting the missed-contact class by
a condition already excluded by missed contact. We do not split it.
There is nevertheless a logical distinction between a named
three-way partition of the terminal row and a strictly smaller
nonempty domain of actual instances. Here C and R are proved empty,
so, under these native inputs, the old complement and M have the
same extension. The real-quadratic positive witness of #326 lies
outside the terminal complement and cannot certify nonvacuity
of C or R. Accordingly this packet cannot honestly certify the
stronger requirement of removing a nonempty subset of the actual
complement. It records exactly the requested terminal application
and assembly, with that limitation explicit. To move the ledger
under the stronger acceptance criterion one must additionally
prove the full missed-contact implication or exhibit an actual
admissible missed-contact restriction. The same-end declaration
to actual covering-mark binding remains unresolved, as #338 notes.

### 6. Verification

Lean and GitHub CLI are not installed locally, and GitHub DNS is
unavailable from the shell. The GitHub connector was used to commit
the module and the equivalent registration changes prescribed by
contribute.py lean-add. CI must check the exact head. No local
execution or successful CI result is asserted here.

## Dependencies

KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN,
KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN,
PQL_ITERATE_FILLED_GRAPH_NATURALITY,
KKL_NATIVE_TERMINAL_HUBBARD_TREE,
KKL_PRIMITIVE_ROTATION_LIMB_CYCLE_DATA,
PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR,
TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS,
PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION,
DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING,
KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY,
TREE_NERVE_FULLNESS, and the already merged #316, #326, #328 and
#337 theorems with their published classical/native interfaces.
No open ledger obligation is assumed other than the explicit
remaining terminal missed-contact statement in the assembly.
For the classical source citations see #328 and #337 (Kiwi 2004,
Douady–Hubbard 1985, Kuratowski Topology II section 61 I theorem 2,
Pommerenke Boundary Behaviour of Conformal Maps chapter 2).

## Boundary

Two named terminal subclasses have exact empty-domain implications;
only terminal missed contact remains in the three-way partition.
No complete ledger closure or explicit false instance is established.
As explained in section 5, the transfer alone does not establish
a strictly smaller residual in the nonempty-domain sense, and
no ledger status change is requested under that criterion.
The strict-prefix missed-contact row, exact marking binding,
incoming-window existence and Wave occurrence remain open.
No physical local connectivity or MLC is claimed. No status
record or workflow changes.

## Attribution

Use the archived physical intersection theorem, the merged
StationaryRelativeCutpoint and StationaryDisconnectedRootOnly
modules, and the inclusive terminal source identification of #326.
The contribution is the terminal specialization and exact case
assembly; not another proof of their mathematical ingredients.
