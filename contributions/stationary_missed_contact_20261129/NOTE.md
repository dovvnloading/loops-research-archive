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

This is not yet a closure of the exact ledger row. Section 6 gives the requested real-slit case and its complementary assembly. An actual mark/sheet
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


### 5. Continuation: the actual wrong-sheet mark test, not just its terminal image

The first proposed falsification test is the exact depth-one witness of
#316/#160 in section 4. In that same ordinary polynomial-like
representative, put \(s=-c_*\). The certified bracket gives
\(1.79<s<1.80\). Hence, using squared rational bounds,
\[
 -1.35<v=-\sqrt{s}<-1.30,\qquad
 -1<a=(1-\sqrt{1+4s})/2<-0.9 .
\]
Together with \(x_4<-1.7\) this gives \(x_4<v<a\), strictly. The
old carrier is the real interval \([c_*,x_2]\) and the pulled carrier
is \([c_*,-c_*]\). Thus both physical accesses of \(v\) occur in
the old, noncentral portion of the slit, not at an attachment or a
marked cut of the central small Julia continuum. The other preimage
\(-v\) of zero is in the interior of \(Q_1=[x_5,x_2]\), since the
actual critical inverse maps \(Q_0\) homeomorphically to \(Q_1\).
For the source covering marking the two inverse-side occurrences
over zero therefore belong to distinct covering lifts.

Now test the *immersion* marking too, rather than just this covering
calculation. The genuine inclusion on the interval complements is
unchanged on both local sides of \(v\). There is exactly one new
carrier component, \((x_2,-c_*]\), attached at \(x_2\) (in \(Q_1\)).
The geometric interval rule of the imported
KKL_IDEAL_PULLBACK_NATIVE (Proposition 6.5) includes the old
central side over \(Q_1\) and the complete new attached-component
boundary there. Consequently the physical support of that
immersion-pulled central mark is contained in \([x_5,-c_*]\);
this is disjoint from both access landings at \(v\). This assertion
also holds for the closure of that mark. It is immaterial which
bank of the negative slit the semicircle uses. This proves that
the proposed explicit witness, despite \(P_1(v)=0\in Q_0\),
does not carry the central geometric \(Q_1\) immersion mark.
It does not exclude arbitrary other native restrictions or prove
emptiness of the residual.

The distinction between literal and geometric ideal pullbacks
cannot be suppressed to manufacture a counterexample. In
[the archived maximal-component slit analysis](../../research/independent_audits/immersion_mark_resolution_20261124/NOTE.md)
and [native marking audit](../../research/independent_audits/native_mark_attack_20261124/NOTE.md),
the geometric slit pullback is determined by the contour collapse,
with the actual proper-path convention tracked separately.
[The canonical-localization uniqueness audit](../../research/independent_audits/issue40_canonical_localization_uniqueness_failure_20261124.md)
also gives a distinct, genuine psi-ql example in which the raw
maximal-subset operation in Appendix A.3.2 has overlapping labels.
Those raw labels are not the connected open interval marking of
Propositions 6.5--6.6. In particular, assigning an overlapping raw
label to a wrong sheet there is not verification of the full
central marking hypothesis here. That audit is not a counterexample
to the repaired geometric marking, and its example is not
the ordinary polynomial-like representative tested above.

The precise unresolved step is still a source-defined map from
the declaration in the ledger to the actual specified endpoint:
neither the phrase in the original selected-predecessor note
(section 7), nor the referee's accepted partition in #316, nor
the later #328/#337 partitions defines the domain of admissible
declarations in a way that identifies the same-end membership in
the selected covering interval. Importing a hypothetical successful
marked-access realization, or defining the declaration to be this
membership, would assume the missing bridge. Likewise one cannot
count an allegedly nonempty successful subclass of missed contacts:
the existing implication from ProperParentSelection contradicts
MissedContact on the exact native chain.

This continuation does not change the mathematical claim or
propose any ledger update. The numerical and marking test above
uses the already established real carrier and the imported
geometric interval rule, rather than presenting arithmetic on
a model slit as a Lean counterexample. The reported CI elaboration
errors in the pre-existing critical_orbit_unique proof have been
addressed by explicit iterate rewrite arguments in commit
bc39c02aad237f1aadfa28e69343411121337be5; the source-level
correction is subject to exact-head CI.



### 6. Real-slit exclusion and complementary assembly

At depth \(n=1\), take the actual real quadratic representative
and the specified deep inner ideal endpoint in the **geometric**
\(Q_1\) immersion-pulled mark. Suppose the mark's entire physical
impression support lies in \([t,s]\) with \(0\le t\le s\le2\);
the map in the physical chart is \(F(z)=z^2-s\).
Require a number \(R\ge0\) with \(t^2-s\ge -R\), that the actual
dividing fixed point has real coordinate \(\alpha<-R\), and that
\([-R,s]\) belongs to the actual filled set. The real segment
has its usual continuous parametrization through zero. These
are independent geometry and map hypotheses, not contact tests
on the restriction or its desired component conclusion.

In the certified #316/#160 representative set \(s=-c_*\),
\(t=x_5\), \(R=a_*=x_3\). Its exact orbit and parameter bracket
give \(0<x_5\le x_2<s<2\), \(x_5^2-s=x_6=-R\), and
\(\alpha_F<-0.9<-R\). The actual pulled tree is \([-s,s]\)
in the filled set, so contains \([-R,s]\). As in §5 the full
geometric central mark, including its sole attachment at \(x_2\),
has physical support in \([x_5,s]\). The two slit banks and tip
are the genuine prime-end circle and their impressions are the
actual real landings. The proper semicircle restrictions between
nearby interior points of \(Q_1\) from #316 are explicit members
of this case, with the declared physical central parent itinerary.
Their selected open covering interval membership is also verified:
the positive segment \([x_5,s]\) maps into \([-R,x_2]\) on the
open critical side, so its slit-bank contour is in the positive
inverse lift of that root limb interval. This lift contains
\(Q_1\) and is selected by §2. The case theorem below does not
need this membership as a hypothesis.


For nonemptiness even after the usual marked-path filters, take the
specified deep end at \(u=\sqrt{s}\) and the other end at
\(w=-89/50\). The exact boxes of #160 give
\(x_5<1.30<u<1.35<1.40<x_2\) and
\(c_*<w<x_4\), as well as
\(x_5<F(w)=7921/2500-s<x_2\).
Take the open upper semicircle with diameter \([w,u]\) in sufficiently
large equipotential disks. Both endpoints lie in the old slit,
and the interior avoids both old and pulled slits, so the inclusion
restriction is the whole path. The chosen deep end is an interior
point of the \(Q_1\) mark and its actual covering image is \(0\)
in \(Q_0\). This witnesses the same-end central itinerary
independently of the other end.

For the marking filters, the original physical cut order is
\(x_4<\alpha_F<-R<R<x_5\), giving ten inner atoms as in
[the archived actual slit-marking construction](../../research/independent_audits/tip_KKL_native_tree_marking_and_marked_wave_breakage_20261109.md)
§§2–3 (use its argument with these actual ordered cuts).
Index the left tip by \(I_0\), the upper bank in increasing
real order by \(I_1,\ldots,I_4\), the right tip by \(I_5\), and
the lower bank in reverse by \(I_6,\ldots,I_9\).
The target path endpoints are \(I_0,I_5\).
The full source covering cut list in increasing order is
\[
x_4,\ -x_2,\ -x_5,\ \alpha_F,\ -R,\ R,\
-\alpha_F,\ x_5,\ x_2,\ -x_4 .
\]
This is obtained by the actual quadratic inverse of each target
cut (use \(F(x_4)=x_5\), \(F(x_2)=R\), \(F(x_5)=-R\),
\(F(\alpha_F)=\alpha_F\), and \(F(\pm R)=x_4\)).
The source endpoints are the left tip \(S_0\) and the upper
interval \(S_8\) between \(x_5,x_2\). Both endpoint pairs
span more than two atoms, so Appendix A.1's short-support
exclusion cannot remove the path. The two coarse immersion
marks are distinct: the extra right tip belongs to the
\(I_5\) pullback, and the old left tip belongs to the \(I_0\)
pullback. Hence the restriction cannot be subordinate to one
immersion block either. Its actual covering image has endpoints
in \(I_5,I_3\), respectively, again spanning at least three atoms.
Thus the example is a genuinely marked proper restriction,
not an invented atom-word path or an assumed execution of a
particular unbreakable Wave. This is a written native nonemptiness
witness; the kernel theorem proves the case implication from
the explicitly described actual geometric inputs.

The actual segment \([-R,s]\) is connected, contains the critical
point zero and avoids the dividing point, hence is contained in
the component \(D\) containing zero. For any \(u\in[t,s]\),
\[
-R\le t^2-s\le u^2-s\le s^2-s\le s.
\]
Thus both \(u\) and \(F(u)\) are in \(D\). This covers the entire
mark including the added slit, even where its direct immersion
image is improper in the old tree complement. The theorem
`real_slit_central_mark_support` proves the support claim using
the real chart and connected-component definition. The theorem
`native_real_slit_no_missed_contact` uses the common nonempty
endpoint limit of #316 and its exact mixed-projection covariance
to exclude the original `MissedContact` predicate. No physical
\(Q_j\)-contact of the supplied endpoint is assumed, and no
selected lift or mark anchor is chosen in this argument.

**Case statements in the requested partition**, with the original
independently supplied native restriction quantifier and horizon
\(1\le n<H\):

* **Proved:** for every restriction with the declared central
  small-Julia parent itinerary satisfying the real-slit geometry
  `RealSlitCentralMarkCase` above, if any \(J_k\cap D\) is empty,
  then the deep footprint is contained in \(L_0^n\) and the
  restriction carries the actual-component address \(w_n\).
  The antecedent is impossible.
* **Remaining:** for every such restriction **not** satisfying
  `RealSlitCentralMarkCase` (including depths \(2\le n<H\)
  and other depth-one geometries or marks), if any \(J_k\cap D\)
  is empty, then the deep footprint is contained in \(L_0^n\)
  and the restriction carries the actual-component address \(w_n\).
  This is `RealSlitComplementaryMissedSelection`.

The registered theorem
`native_missed_selection_from_real_slit_complement` proves
the original `MissedContact → ProperParentSelection`
implication from the single named remaining statement, invoking
the real-slit exclusion theorem on the other branch. The same
endpoint, tail data, and exact existing component/address predicate
are used. The physical chart, actual segment parametrization and
full mark support are explicit source-level interfaces.

**Scope:** the real-slit case is nonempty among the native
restrictions with declared itinerary *before* testing for a miss.
It is not nonempty among already-missed-contact records. Indeed
`selection_excludes_missed_contact` shows that no successful
subclass of those records can be nonempty. Therefore the remaining
statement is extensionally equivalent to the original implication
on the already-missed-contact domain: all missed-contact records
are necessarily outside the discharged case. This is the requested
geometric case partition of the underlying restriction domain,
not a strict logical strength reduction of the already-missed-contact
obligation. No full closure or independently successful subclass
of missed contacts is claimed.


## Dependencies

KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN,
KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN,
KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH,
PQL_ITERATE_FILLED_GRAPH_NATURALITY,
TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS,
KKL_IDEAL_PULLBACK_NATIVE (geometric marking test only),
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
itinerary. Section 6 supports recording the proved real-slit case and
its complement under the requested geometric partition convention.
Keep the exact row open under the stricter smaller-missed-domain
criterion; no nonempty successful missed-contact class is claimed.
The terminal-depth complement is not closed. The explicit wrong-sheet
example is not mislabeled as a full-itinerary counterexample.
Local Lean is unavailable; build and intake require repository CI.
