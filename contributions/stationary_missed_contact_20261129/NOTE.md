---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_MISSED_CONTACT
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-missed-contact-20261129"></a>

# Whole lifted ideal intervals control their physical endpoint footprints

## Claim and current boundary

For a genuine connected covering-pulled ideal interval above the open critical
limb, whose **whole** impression support contains an independent point of
the canonical small Julia predecessor, every endpoint in the interval has
all its physical parent footprints in the critical limb. No point of the
supplied endpoint footprint is required to meet a selected small Julia set.
The result is at arbitrary finite depth, including the terminal horizon.

This is not yet a closure of the exact ledger row. An actual mark/sheet
identification is necessary; #316 explicitly left physically unresolved
ideal labels in its complement. We do not infer that identification from
a list of declared labels or from the conclusion of KKL Lemma 6.31.
The new result is a sufficient geometrical recognition theorem, not a
claimed nonempty successful subclass of missed contacts.

## Evidence

Let X be the actual filled set, D its open critical limb, a its dividing
fixed point, T its physical Hubbard carrier and Q_j its canonical
small-Julia predecessor sequence. Use the same actual M_k, proper P_n,
filled graph I_n and cofinal tails S_m as merged #316. Put
E = intersection_m closure(S_m). The exact mixed-projection theorem
gives E nonempty, E contained in K^n, J_k = M_k(E), and on E
M_k = F^k I_n. These identities do not choose an inverse sheet.

### 1. The root sector

The following geometric argument applies to a sector bounded by two
distinct inner prime ends represented by disjoint outer-to-inner arcs
landing at a, with physical closed-sector intersection with T contained
in (T intersect D) union {a}. Its ideal interval B_0 is the open interval
between the two cuts on the D side. Write Imp(t) for the entire relative
prime-end impression, not just the principal set.

Every impression on B_0 lies in T intersect (D union {a}): a sufficiently
small ideal collar of its interior point lies on that side of the cuts.
If such an impression contains a, #328 gives the singleton {a}.
A third interior singleton-a end would have a simple access to a in this
sector (take an ideal radial arc, truncated to the sector and joined to the
outer edge there). This splits the sector into two closed physical sides
whose union contains T intersect D and whose intersection there is empty:
the new cut and the original cuts avoid T except at a. Each side contains
a nonempty open ideal subinterval of B_0. Neither subinterval can have all
impressions equal to {a}: the inverse annulus uniformization would extend
continuously there with constant value a, and Schwarz reflection across
that circular arc and the identity theorem would force it to be constant.
Thus each side meets T intersect D. This contradicts the connectedness
proved by #337. It follows that Imp(t) is wholly in D on B_0.

The kernel theorem `open_limb_sector_support` isolates this argument
from the usual planar cut and analytic noncollapse inputs. It does not
postulate that a is absent from the sector's impressions. The sector
construction must be tied to the actual native marking, not an abstract
circle order. KKL section 4 before Lemma 4.8 names the Caratheodory
boundary of the physical limb as an ideal multi-interval. For the
recognition theorem here we use the concrete sector above; we do not
silently assert that every unresolved declaration in the ledger has
already been realized by it.

### 2. Whole support rather than the endpoint's contact

Let A be the actual source inner ideal circle of
U^n minus P_n^{-1}(T), and B a connected lifted open interval above B_0.
Let G be the impression graph in A times X, with physical coordinate
z obtained using I_n on K^n. Its graph is closed: a convergent sequence
of pairs in the impression graph can be approximated by interior
points whose ideal coordinates and physical positions converge to the
two limiting coordinates. Equivalently take the closed graph of the
interior uniformization in the product of the compactified annulus
and the ambient compact carrier neighborhood, and restrict to the
inner circle. Each fiber is a nonempty connected compact impression,
by the usual nested closed crosscut neighborhoods. Projection p:G→A
is a closed surjection by compactness. The physical coordinate z is
continuous. The pulled physical carrier belongs to the filled graph
because P_n^{-1}(K^0)=K^n.

Hence C_B=z(p^{-1}(B)) is preconnected by the closed monotone preimage
theorem of StationaryMonotoneGeometry and continuous image. This is
true even when the individual impressions are not singletons.
The proper covering's ideal extension maps B into B_0, and continuity
of P_n at each physical impression point gives F^n(C_B) contained in D
using step 1. This inclusion is covariance for impressions, not an
assumption about the given path.

Suppose the whole support has one independent point v in Q_n.
For each k≤n the canonical small-Julia parent identities put F^k(v)
in Q_{n-k}, hence D. The set F^k(C_B) is preconnected and avoids a:
otherwise F^n(C_B) would contain the fixed point a, contrary to the
terminal support. Since it contains F^k(v) in the component D of
X minus {a}, the entire set is in D. This holds simultaneously for
all points of all impressions over B. The anchor is a point of the
interval's support, not an anchor chosen in any J_k.

The source geometry supplies such an anchor for a **selected** open
covering lift: choose a repelling periodic point u in Q_0 outside the
finitely many critical values of F^n. A rational external access
lands at u. The corresponding relative prime end has singleton
impression by the finite-orbit singleton-fiber argument of #328
(the argument applies to any finite-orbit point). Choose a tail in
that access and lift it by the local inverse at the selected preimage
v=phi_0^n(u) in Q_n. The proper covering extends to the ideal circle
(KKL A.3.1), and this lift belongs to a unique interval over B_0.
Its impression contains v. Existence of u uses the nondegenerate
little Julia continuum and density of periodic points for its
straightened first return; it is not a property of the endpoint
under investigation. A distinct inverse sheet must not be called
this selected sheet merely because its terminal ideal label is B_0.

Theorems `marked_interval_support_preconnected` and
`marked_interval_all_parent_support` give the corresponding
topological and dynamical statements without physical local
connectivity or a chosen point in the supplied endpoint footprint.

### Intrinsic root mark and uniqueness of the central lift

The root sector need not be guessed from a chosen accessible ray.
There is also an intrinsic characterization using the full relative
impression graph. Let A_0 be the inner ideal circle and G_a the set
of ideal points whose impression contains a. The graph is closed
and every impression is a nonempty continuum. By #328, G_a consists
of singleton-a impressions. It is closed, and has no nonempty open
interval, by the analytic noncollapse argument above.

Every remaining impression avoids a and hence lies in exactly one
component of X minus {a}. The sets of ideal points labelled by those
components are open, by upper semicontinuity of the impression
correspondence and the finite, relatively open limb partition. Each
limb of T has at least one such end: every point of T is approached
from its dense complement and hence belongs to some impression.
The source primitive cycle supplies a nonempty small Julia continuum
in each limb (the first q cycle members are in the q cyclic limbs).
Apply #337 with that mark and that limb to obtain connectedness
of each actual punctured limb intersection, not only of the critical one.

If two distinct components of A_0 minus G_a were labelled by the
same limb, choose two points of G_a separating the two components
in circular order. Their ideal radial access arcs in an annular
chart land at a and are disjoint except at a. Cut at a common
outer circle, which may be chosen inside a collar of the carrier.
The two arcs and the outer boundary split the collar disk into two
closed physical sectors intersecting T only at a along the cuts.
Each selected interval has impression points of the same punctured
limb on its side. This disconnects that limb intersection, a
contradiction. The assertion that each side has points other than
a uses the connected-impression label, not a prescribed principal
point. Thus there is exactly one open ideal interval for each
physical limb, and exactly q separating singleton-a gates. This
identifies the root open interval intrinsically, with no LC or
replacement of T by a model tree. The usual Caratheodory boundary
of the punctured limb is this interval: for a point other than a,
impression contact and whole impression support in that limb
coincide. The first of the new kernel lemmas
`relative_impression_limb_support` makes precisely this latter
implication, and `root_mark_covariance_support` passes it through
the actual covering to the full source impression graph.

The central lift chosen in step 2 is unique even if an endpoint
has more than one access. Let u be the regular periodic root point
there and t its singleton relative ideal end. Each component of
the covering preimage of the open root interval has exactly one
ideal lift of t. As u is a regular value of the full P_n, its
preimages have disjoint inverse neighborhoods. A sufficiently
short access tail at t lies inside such a target neighborhood
of u; its distinct covering lifts lie in the distinct inverse
neighborhoods and land at distinct physical preimages of u.
This uses the genuine covering extension, not an assignment of
physical points to symbolic labels. If two lifted intervals each
contained a Q_n anchor anywhere in their whole impression support,
step 2 would give critical-limb itineraries for both of their
lifts of t. One-step critical inverse uniqueness, iterated n
times, would make their physical preimages equal, a contradiction.
Thus the interval constructed by the independent anchor is the
unique open covering lift with a Q_n support contact. The kernel
lemmas `critical_orbit_unique` and
`two_anchored_lifts_not_disjoint` prove the uniqueness argument;
distinctness of physical landings at the regular root end is
the explicit local-cover input.

This is stronger than merely assuming all intermediate contacts:
it proves them for an actual selected covering interval, for
every end in that interval, and characterizes the interval
uniquely by an independent mark anywhere in its support. It
still does not identify a particular unresolved immersion or
declaration record with membership of that interval. In
particular the original source's proof-used endpoint assertion
cannot be used to make that last identification.

### 3. The actual mixed projections

When the declared endpoint is in that actual selected open lifted
interval B, the graph contains (endPoint,I_n(v)) for every v in E:
its path tails converge to the specified ideal endpoint by properness,
and v is a physical cluster point. Apply step 2 and the exact M_k
identities to each v in E. It follows that every J_k is nonempty and
J_k contained in D. This is formalized in
`marked_lift_no_missed_contact`. The resulting contradiction
excludes the exact `MissedContact` predicate for this geometric
class. There is no assumption of a contact with D or Q_j in any
given endpoint footprint.

### 4. Why the missing identification matters

There cannot be a nonempty successful subclass of the missed-contact
row: its demanded conclusion already implies all the contacts.
For positive depth use the common point x furnished by
ProperParentSelection. At k<n put j=n-k>0, and the prescribed
inclusion puts F^k(x) in L_j, hence D. At k=n, the j=1 inclusion
puts F^{n-1}(x) in L_1, so F^n(x) belongs to L_0 subset D by the
actual parent map. This proves `selection_excludes_missed_contact`.
It does not itself prove that the class is empty.

In particular a root contact does not select the inverse sheet.
For the genuine real Misiurewicz parameter c_* in merged #316
(the exact rational interval certificate of #160), Q_0=[-a_*,a_*],
a_* between 1/5 and 1/4, T=[c_*,x_2], and the dividing point is the
negative fixed point. Choose u in the interior of Q_0, e.g. u=0,
and v=-sqrt(u-c_*). Then v is in the noncritical real limb, in the
interior of T, and F(v)=u is in Q_0. A small upper semicircle from
v to a nearby distinct point of the negative inverse interval is
a proper inner-ended path both in the original disk minus T and in
the depth-one disk minus P_1^{-1}(T) (choose the same large
equipotential disks as #316). Indeed the full inverse of T is the
real interval [-|c_*|,|c_*|], and both endpoints lie in its interior.
Its actual mixed projections have J_0={v} outside D, J_1={u} inside
Q_0. This example has the **wrong** selected sheet. It is therefore
not a counterexample to the exact row with a genuinely selected
same-end central itinerary. It disproves the proposed inference
from the exact mixed-projection identities, the connected root,
and even terminal small-Julia contact alone.

The outstanding identification is that the particular supplied
deep endpoint's declared itinerary belongs to the selected open
covering lift, as opposed to a weaker immersion-pulled label or a
path-level label without tracking the same endpoint. KKL Appendix
A.3.2 permits extra attached-component ideal intervals under
immersion pullback; the proof cannot discard these by treating
immersions as coverings. Neither #316's source assumptions nor
the ledger specify a formal map from the unresolved declaration
to membership of B. The statement in KKL Lemma 6.31 about the
selected physical endpoint is the conclusion under audit, not an
available hypothesis. A proof of that remaining binding, or an
actual wrong-sheet path satisfying the *full* declared itinerary,
is still needed before this row can be recorded proved or false.

## Dependencies

KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN,
KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN,
KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH,
PQL_ITERATE_FILLED_GRAPH_NATURALITY,
KKL_NATIVE_TERMINAL_HUBBARD_CARRIER_FULLNESS,
the proved physical-root theorem from #316, the singleton-impression
theorem from #328, native root connectedness from #337, and the
closed monotone preimage theorem already in StationaryMonotoneGeometry.
Standard compactness, crosscut separation, proper covering ideal
extension (KKL Appendix A.3.1), and Schwarz reflection/identity
theorem are used for the concrete geometric application. No open
ledger row is taken as established. Source:
https://arxiv.org/html/2606.27272v1 sections 2.4–2.5, 4, 6.2,
Appendix A.1 and A.3.

## Boundary

The general marked-lift recognition theorem does not establish
membership in the selected lift for every unresolved declared
itinerary. No exact row status change is proposed. It is not a
decomposition claiming a nonempty successful missed-contact class.
The terminal-depth complement is not closed. The explicit wrong-sheet
example is not mislabeled as a full-itinerary counterexample.
Local Lean is unavailable; build and intake require repository CI.
