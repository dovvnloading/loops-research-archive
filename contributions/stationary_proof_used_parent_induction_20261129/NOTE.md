---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-proof-used-parent-induction-20261129"></a>

# Proper-cover endpoint covariance and the physical-root class of PUS

## Claim

For every finite depth (1\le n<H=b+2), in the actual native stationary
Kahn/KKL tower, take an independently supplied proper restriction with a
specified deep inner ideal endpoint. For the physical-root class defined
below, its **entire endpoint footprint** belongs to the canonical
(Q_0)-selected (L_0^n), and its successive parent component entries are
exactly (w_n=(L_0^1,\ldots,L_0^n)). No restriction, endpoint occurrence,
incoming/outgoing host, or source Wave is asserted to exist by this
conditional theorem. No selected collar or selected-component anchor is an
input. The class complement is the remaining compatibility problem.

This is a proposed case decomposition, **not** a full closure of PUS.
We retain the distinction between the source's ideal labels and their
physical supports. In particular, we do not identify a bare ideal label
with a physical landing point.

## Evidence

### Source objects and independent case test

Use the exact definitions in
[the selected-predecessor note](../../research/mlc_unified/kkl_stationary_n2_selected_predecessor_endpoint.md),
§2, Lemmas 2.1–2.2 and §7:
(X=K(F)), (D=\mathfrak L_0), (a=\alpha_F), (Q_0) the critical
primitive small Julia continuum, (Q_{j+1}=\phi_0(Q_j)),
(L_j=L_0^j), (L_0=T\cap D).
The branch (φ₀) is the unique inverse in (D) above (D). The
canonical (L_{j+1}) is a **whole** component of (F^{-1}(L_j)) containing
(Q_{j+1}). This fixes the component sequence independently of the path.

Use [filled-graph naturality](../../research/mlc_unified/pql_iterate_filled_graph_naturality.md),
§3: (P_n:U^n\to U^0) is the proper degree-(2^n) covering (branched on
the full surfaces); (I_n:U^n\to U^0) is the immersion.
(P_n^{-1}(K^0)=K^n) and (I_n|_{K^n}:K^n\cong X) is a
homeomorphism. On (K^n), (P_n=F^n I_n).
For (0\le k\le n), use the actual intermediate projection (M_k)
obtained by following the last (k) covering arrows to stage (n-k)
and then immersing to stage 0. Thus (M_0=I_n), (M_n=P_n).
The commuting fiber-product squares and the adjacent filled-set identities
give (M_k(z)=F^k(I_n(z))) on (K^n). This uses the actual intermediate
maps, not an extension of (F) to arbitrary ambient paths.

Fix the deep endpoint of the supplied proper path (reverse its
parameterization if necessary). Take cofinal connected nonempty tails
(S_m=\gamma((0,r_m))), (r_m\downarrow0). In the ambient stage-0 surface put
$
 J_k=\bigcap_m\overline{M_k(S_m)}^{U^0}.
$
All these are defined without reference to (L_j), and use the same
endpoint occurrence, not unrelated branches of a trace. Inclusion of
(X) into (U^0) is implicit in the following tests.

**Physical-root class:** (a\notin J_n); (J_k\cap D\ne\varnothing)
for every (0\le k\le n); and either (T\cap D) is connected or
(J_n\cap Q_0\ne\varnothing). These are raw physical tests: there is
no (J_0\cap L_n) test, no choice of a point known to be in (L_n), no
ambient collar confinement, no required singleton landing, and no
identification of the host. The connected-root alternative always holds
in the LC physical category by the proved
KKL_STATIONARY_LC_TERMINAL_SHEET_MCI.
The central-contact alternative allows a disconnected root. A raw
ideal-only parent label whose physical limb contact is not established
is **not** silently declared to pass these tests.

The inner-end hypothesis means the proper path's endpoint is on the
inner ideal circle of (U^n\setminus P_n^{-1}(T)), not the outer one.
In the native annular uniformizations, the proper covering between the
complementary annuli carries this end to the inner ideal circle (the
preimage of the compact carrier is the compact pulled carrier). Thus
some sufficiently short terminal tail maps into a relatively compact
inner neighborhood in (U^0); all its cluster points are in (T).
For this last assertion, the annular uniformization is a homeomorphism
on the open complement: approaching its inner end leaves every compact
subset of the complement, and a sufficiently short inner neighborhood
is separated from the outer end. The closed carrier is compactly inside
the ambient disk. We may reindex the tails after this one shortening.
This supplies compactness of the **terminal image tail closure**
and (J_n\subset T); it does not assume compactness of the source
tail or a physical landing point. These two consequences of an
independently supplied proper inner end are the explicit topological
inputs of the Lean theorem.

### Derive the common endpoint continuum from properness

For (E=\bigcap_m\overline{S_m}^{U^n}), properness of (P_n) makes
(P_n^{-1}(\overline{P_n(S_0)})) compact. Every source tail closure is a
closed subset of it. Nested compactness and connectedness give a
nonempty connected compact (E). For each continuous (M_k) we have
$
 M_k(E)=\bigcap_m\overline{M_k(S_m)}=J_k.
$
Indeed continuous images commute with closure of a relatively compact
set and with decreasing nonempty compact intersections. This proves
both directions, including the existence of a single limiting source
point for a given projected footprint point; no assumed cofinal inverse
collar is used.

Since (P_n(E)=J_n\subset T\subset K^0), we get (E\subset K^n)
from the native graph identity. Put (C=I_n(E)\subset X).
For (0\le j\le n), the actual physical parent footprint is
(A_j=F^{n-j}(C)=J_{n-j}) viewed in (X).
Each is nonempty connected and (F(A_{j+1})=A_j). The theorem binds the
independently supplied ambient restriction to this actual physical
chain; it does not assume an independently supplied physical inverse
section or endpoint.

### Induction on the selected physical components

The root footprint omits (a). Since (F(a)=a) and
(F(A_{j+1})=A_j), every (A_j) omits (a). Connectedness and the raw
contact with (D), a component of (X\setminus\{a\}), force
(A_j\subset D) for every (j). In particular (A_0\subset T\cap D=L_0).

Let (B) be the actual connected component of (L_0) containing (Q_0).
In the connected-root case (B=L_0); in the contact case
(A_0\subset B) by connectedness and the common actual point with
(Q_0). This is a root test, not contact with the unknown selected
depth-(n) component.

At depth one, the inverse in (D) gives
(D\cap F^{-1}(B)=L_1).
To see equality with the *full* selected component, the inverse of
(B) is connected and contains (Q_1), hence is contained in (L_1).
Conversely the image (F(L_1)) is connected in (L_0) and contains
(Q_0), so lies in (B); also (L_1\subset D).
This handles a potentially disconnected (L_0) without replacing the
chosen component by the whole inverse sheet.
It follows that (A_1\subset L_1).

For (1\le j<n), (L_j) is connected; the same inverse-branch
argument gives (D\cap F^{-1}(L_j)=L_{j+1}).
If (A_j\subset L_j), then (A_{j+1}\subset D\cap F^{-1}(L_j))
and therefore (A_{j+1}\subset L_{j+1}). This proves containment at
every depth in the positive class, not just at its deepest point.

To verify the actual-component word, for every (x\in A_j), (j>0),
the selected component is the full component
$
 L_j=\operatorname{Comp}_x((F^j)^{-1}(L_0)).
$
For (j=1) this is the proved predecessor component anchored at any
point of (A_1\subset L_1). For the induction, (F(x)\in A_{j-1});
the component-of-a-pullback composition identity
(StationaryPhysicalItinerary / SaturatedTelescope) gives the displayed
equality from the actual component at (F(x)) and the one-step
component at (x). Thus reading the components of the **same** endpoint
in root-to-deep order gives (w_n). This addresses the carrier, not just
the bigger terminal limb sheet.

### Exact case decomposition

On the domain of independently supplied depth-(n) proper inner-end
restrictions following the declared central parent itinerary, let
PUS-physical-root be the restriction of PUS to the three raw physical
tests above, and PUS-complement be its restriction to their negation.
These disjoint classes exhaust that domain by excluded middle.
PUS-physical-root proves the entire component/address assertion for
every (1\le n<H); PUS-complement is not an equivalent reformulation
on the whole domain. In particular the proof above applies to
physically realized open-limb labels with no terminal cutpoint in the
LC category, and to root small-Julia contact with the same avoidance
and limb contacts without LC.

The Lean module `StationaryProperParentSelection.lean` gives
`proper_tail_covariance`, `proper_path_tail_data`,
`central_parent_induction`, `physical_root_case_selection`,
`direct_Q_parent_case`, `actual_parent_word`,
`parent_selection_partition`, and `native_selection_from_complement`.
The final theorem uses the proved positive case directly and requires
only the complementary case hypothesis; `actual_parent_word` extracts
an ordered tuple from one common endpoint point, not independent
anchors at different stages; `ComplementaryParentSelection` denotes only the
complement. Every word entry is an equality of whole connected sets.
The tests and conclusions are about the actual endpoint footprints
of the ambient maps and the actual filled graph. They are not a
finite labelled surrogate.

### Actual nonempty class (native restriction witness)

The conditional row quantifies independently supplied proper restrictions;
it does not demand that we construct the occurrence of a particular
unbreakable Wave. To exhibit a nonempty class of such native inputs,
use the actual periodically repelling quadratic parameter from the
merged [exact native first-return audit](../../research/independent_audits/virtual-reached-clock_20261126/NOTE.md),
§4.2, reviewed in [#160](https://github.com/dovvnloading/loops-research-archive/pull/160).
This is not using that PR's open target as a hypothesis: its independently
proved parameter calculation and KL first-child construction give the
following concrete input. Let \(x_j=f_c^j(0)\) and let \(c_*\) be the
unique root of \(x_6+x_3=0\) in
\((-179033/100000,-179032/100000)\). The cited rational interval
certificate gives \(a_*=x_3\in(1/5,1/4)\), \(x_6=-a_*\),
\(x_4<-17/10\), \(x_5>6/5\), \(x_2>7/5\), and the primitive
period-three central quadratic-like first return \(f_{c_*}^3\).
Its critical point has finite orbit ending in the repelling period-three
cycle. The same source verifies periodic repellence and the
rotation-\(1/2\) limb data. This is a real Misiurewicz quadratic.
The witness is for the conditional compatibility row (which has no
\(q>b\) hypothesis), not the later high-type Wave count.

Here is the physical carrier check. The critical little filled set is
exactly \([-a_*,a_*]\). The cited audit proves this interval lies in
the central first-child domain and is invariant under the proper
degree-two return. To prove equality, straighten the connected return
using the imported DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING.
The straightened quadratic has critical value \(s\ne0\) mapping to
a distinct fixed point \(p\); \(p^2+s=p=s^2+s\) forces \(p=-s\),
hence \(s=-2,p=2\). The filled set of \(z^2-2\) is \([-2,2]\),
as follows also from \(z=u+u^{-1}\), which semiconjugates squaring:
points off this interval have \(|u|>1\) and escape. Under the
straightening homeomorphism the two interval endpoints \(a_*,-a_*\)
map to \(-2,2\); the connected interval image contains both ends
and is the whole filled interval. Thus there are no extra points
in the critical little filled set.

The other two cycle members are
\(K_1=[c_*,x_4]\), \(K_2=[x_5,x_2]\). The ambient real invariant
interval contains the real segment \([c_*,x_2]\); this segment joins
all three cycle members. In the native LC physical category the
filled set is a dendrite (KKL_STATIONARY_LC_TERMINAL_SHEET_MCI).
Here local connectivity also follows from the classical postcritically
finite Misiurewicz theorem. Its unique arcs between real points
are those real segments. Consequently the native least carrier
\(T\) is exactly \([c_*,x_2]\). The dividing fixed point is negative;
\(K_2\) lies in the critical limb and \(f(K_2)=Q_0\).
The proved unique critical-limb inverse therefore gives \(Q_1=K_2\).
The full depth-one pulled carrier is
\[
 f^{-1}(T)=[-|c_*|,|c_*|],
\]
since \(w-c_*\) is nonnegative for \(w\in T\), and
\(x_2-c_*=c_*^2\).

Take an ordinary polynomial-like restriction of \(f_{c_*}\) over
a sufficiently large equipotential disk and its degree-two preimage,
with the inclusion immersion (a native special case of the
Kahn/KKL pair). Pick two distinct sufficiently close real points
\(u,v\) in the interior of \(K_2\). The upper semicircle with diameter
\([u,v]\) is in the source and target disks because \(K_2\) is compact
in both; its interior is off both real carriers. Its endpoints
are distinct inner ideal accesses in the two interval complements.
The path is proper on both surfaces, and since the entire open
target path lies in the source complement, its restriction through
the inclusion is the whole path. Orient the specified deep endpoint
toward \(u\). The actual two parent footprints are
\(J_0=\{u\}\subset Q_1\) and \(J_1=\{f(u)\}\subset Q_0\).
They have the declared physical \(Q\)-parent itinerary and satisfy
all three independent tests. Depth \(n=1\) belongs to \(1\le n<b+2\).
The same witness works for all choices of sufficiently close interior
endpoints, not just one chosen coordinate. Thus the case is nonempty
on native independently supplied restriction inputs, rather than
on an invented symbolic tower.

In Lean, direct_Q_parent_case proves the raw-mark inclusion test for
nonempty physical footprints supported in the declared Q-parent
continua, and the main theorem handles arbitrary proper restrictions
in the wider physical-root class. The explicit parameter and the
existence of the ordinary source proper restriction above are
source-level identification/nonvacuity arguments; we do not claim a
formal construction of the KKL proof-used leaf family. In particular
we do **not** assert that the displayed semicircle is a member of a
particular \(A_n\) selected by an unbreakable-Wave execution. If
"proof-used" is strengthened beyond the ledger's independently
supplied conditional domain to require a specified such execution,
its actual occurrence remains in the separate incoming-window gate.

## Dependencies

Use only the following proved/imported ledger results as mathematical
inputs: KKL_PRIMITIVE_ROTATION_LIMB_CYCLE_DATA,
KKL_NATIVE_TERMINAL_HUBBARD_TREE,
KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH,
KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN,
KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN,
PQL_ITERATE_FILLED_GRAPH_NATURALITY,
TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS,
KKL_STATIONARY_LC_TERMINAL_SHEET_MCI (for the LC corollary and witness),
DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING (witness only).
The actual parameter and native return calculation in #160 §4.2 are
used as an already established geometric construction, not as an
assumption of its open ledger obligation.
Use standard compactness, continuity and annular ideal-end definitions
of the native source. Formal proof dependencies are the already merged
StationaryPhysicalItinerary, SaturatedTelescope, PrimeEndSectorImpressions
and LeastSaturatedCarrier. The proof does not assume any open MCI, KSEP,
EGC, N2 or incoming-window row.

## Boundary

The residual is PUS-complement: a supplied central parent itinerary with
terminal cutpoint in the footprint, missing physical limb contact, or
a disconnected root without actual Q0 contact. Ideal-label
identification in those cases is not supplied. No implication from a
symbolic parent word to the physical tests is asserted. In particular
we are not claiming full closure of the ledger row or the existential
incoming anchor. The proof does not distinguish distinct prime ends
with the same footprint, assert a unique host, or infer that a path
is embedded or component maximal. The positive claim is component
and actual-component address only.

The source will be credited only after an exact-head Lean kernel build
and transitive axiom audit. Local Lean and networked checkout are not
available. Contribution validation is via the repository's existing CI.

## Attribution

Kahn–Kapiamba–Lyubich, arXiv:2606.27272, §2.4–2.5, §6.2 and Appendix A
(ideal paths and covering restrictions). The archive's two selected-chain
lemmas and the native Kahn iterated filled-graph theorem do the
source-specific work. Prior title-matching PRs and referee reports:
[#194](https://github.com/dovvnloading/loops-research-archive/pull/194)
(closed, kernel failure and missing actual ambient hypotheses),
[#212](https://github.com/dovvnloading/loops-research-archive/pull/212)
(merged physical-component recognition, no ambient proper path binding),
[#245](https://github.com/dovvnloading/loops-research-archive/pull/245)
(closed; assumes an ambient selected collar/anchor, proves limb sheet
rather than selected carrier). This proof uses their geometric results
where applicable but derives the physical footprint from properness of
the actual covering rather than assuming that collar or anchor.
