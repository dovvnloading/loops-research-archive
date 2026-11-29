---
ledger: H1_CELL_TREE_EXTRACTION
result: obstruction
ai: OpenAI ChatGPT, GPT-6.2
human_review: none
---

<a id="h1-rooted-finite-factor-20261128"></a>

# No nontrivial finite deterministic vertex compression of the native rooted decoration package

## Claim

The finite marked-vertex route to H1's atomic incidence and partial cellular
dynamics fails already on the **actual direct-decoration rooted package**,
even if arbitrary clustering of the finite-word atoms is allowed. This is
not the previously proved cardinality obstruction to injectively naming all
Cantor components.

Let P, K_0, phi_b, Q_w, K_w, E_a be the actual source-defined puzzle,
terminal root, two physical inverse branches, finite cylinders, finite
preterminal little Julia continua, and infinite end continua of the proved
DIRECT_DECORATION_PULLBACK_COMPACTIFICATION. Write g=f_c^q, F=union_w K_w,
U=F union union_a E_a, and F_w=phi_w(F), the actual finite descendants of
a prefix w. In particular F_w is a subset of the literal physical cylinder
Q_w, not a collection of abstract labels. Let pi be any observation on
the physical carrier. The only required dynamical condition is

  x,y in F minus K_0, pi(x)=pi(y) => pi(g(x))=pi(g(y)).

This is strictly weaker than existence of a deterministic cellular action
on the image of the entire carrier; it does not even require recognition
of root versus non-root status. The separate terminal-cycle root arrow is
not used.

1. **Every prefix carries all finite labels.** If pi(F) is finite and the
   equality condition holds, pi(F_w)=pi(F) for every finite word w. This
   is an exact physical statement, with no continuity assumption.
2. **Every actual end carries all finite labels.** If pi is continuous on
   a compact carrier containing F, then pi(F) is a subset of pi(E_a)
   for every infinite address a. Thus if pi(F) has two distinct labels,
   *every* end has a nonsingleton image. In particular retaining even
   one end as a single quotient atom is impossible under this finite
   deterministic compression.
3. **Full finite vertex route dead.** If pi is continuous on a compact
   carrier containing U, and pi(U) is contained in a finite marked
   vertex set, then either pi(U) is a singleton or there are actual
   nonroot points x,y in finite atoms having the same label but
   different next-return labels. No assumption of injectivity on
   distinct atoms is made. This rules out nontrivial finite clustering
   as a replacement for the whole rooted inventory's compatible
   deterministic partial dynamics.
4. **Finite-horizon failure certificate.** If a particular finite prefix
   w omits any of the finite labels, a nonempty suffix v of w has actual
   descendant points x,y in F_v with equal labels and unequal actual
   g-image labels. This does not assume continuity or global compatibility;
   the first failure is within |w| shifts of the specified prefix.

5. **Strictly finite depth budget.** Even without continuity or any
   infinite-end demand, choose a root point z and one actual branch b.
   At depths 0 through N follow its physical pullbacks phi_b^i(z).
   If the root label is protected from all N positive-depth occurrences,
   then fewer than N+1 distinct available labels forces a one-step
   return collision between two positive-depth occurrences, each of
   depth at most N. No separation of siblings or distinctness at other
   depths is assumed. Indeed, equality at unequal depths and successive
   exact returns would imply equality of the protected root label and
   a positive-depth label, so absent a collision the N+1 labels are
   distinct. This is a bounded-depth test on the actual branches:
   even a root-protecting finite-horizon encoding of one branch must
   allocate at least N+1 labels if all these returns are demanded.

These are proposed obstruction results, subject to the existing Lean
compiler and transitive dependency audit. H1 itself is not refuted.

## Evidence

The module formalization/weighted/NativeRootedFiniteFactor.lean works with
the actual complex polynomial iterate QuadraticEscape.orbit c q. Its
structure Native records only the physical puzzle and inverse branch data
from the closed direct-decoration theorem; the functions liftWord,
cylinder, atom, finiteAtoms, descendants, addressPrefix, endFiber, and package
construct the actual geometric sets by images and nested intersections.
In particular no abstract finite-state dynamics or symbolic substitute
carrier is used as a hypothesis. The branches are defined on the closed
puzzle and may be extended arbitrarily as functions outside it; all
applications in the proofs are inside the puzzle. Each finite lift
lands in the puzzle and the actual polynomial deletes its first symbol
(physical_shift, physical_descendant_image). The root-gap hypothesis
is used to prove that every nonempty physical word avoids K_0, so
no shift is illicitly applied at the critical root.

For clarity the complete native input identification is supplied by
research/mlc_unified/virtual_cantor_pullback_compactification.md, §3
(eq. 3.1–3.3), §5 and Theorem 7.1. The two selected closed proper
degree-one inverse branches are homeomorphisms onto their actual puzzle
pieces, the root lies in P outside the two pieces, and the source proves
that the finite and infinite fibers are the actual components of U.
The exact shift is the prefix-deletion physical polynomial g, while
the empty root has a distinct terminal-cycle transition. The present
Lean definitions are those same compositions/images/intersections.
The physical inverse map and root gap, not a symbolic surjection,
are the inputs. The proof derives compactness and connectedness
of the nested actual cylinders from those branch maps. The only
hypotheses on the proposed quotient are the route being tested
(continuity, finite image, equality preservation, optional end
clustering).

**Proof of the obstruction.** For a given prefix w, choose a physical
representative x_s in F for each observed label s. Lift x_s by phi_w.
If two lifted representatives have the same label, repeated actual g
arrows while nonroot force the two original labels to agree.
Consequently s -> pi(phi_w(x_s)) is an injection from pi(F) into
pi(F_w), whereas F_w is contained in F. Finiteness forces equality.
The same injection argument, using only equality preservation through
the prefix, shows that a missing label yields two representatives
whose lifted labels coincide but original labels differ. Follow
their actual images until the first unequal next label. The retained
nonempty suffix v and its two descendants are the failure certificate;
the finite argument never extends the deletion shift past the root.

For an infinite address a and any s in pi(F), every closed prefix
cylinder contains a finite descendant labeled s. In the compact
carrier C the sets C intersect Q_(a|n) intersect pi^(-1)({s}) are
nonempty nested compacta. Their intersection yields a physical point
of E_a with label s. This proves the all-label assertion on every
actual end, without assuming the end is a point, using a shrinking
rate, or invoking local connectivity. If one end is mapped to a
singleton, all finite labels therefore agree. For a finite image on U,
each end is connected and its continuous image is a connected subset
of a finite Hausdorff set, hence a singleton. All these singletons
contain the common finite label; consequently pi(U) is a singleton.
Contraposition gives the explicit nonroot collision when any
distinction survives.

The principal new theorems are native_prefix_label_saturation,
missing_prefix_label_forces_conflict, native_every_end_contains_all_labels,
native_nonconstant_factor_splits_every_end, native_finite_factor_constant,
native_finite_vertex_route_dead, and native_root_guard_finite_depth_budget.

**Earlier work and novelty boundary.** Reviewed previous H1 PRs #155,
#190, #200, #205, #217 and #220 and their independent referee comments.
The accepted #155 construction for the actual 3/9 tip places infinitely
many unmarked atom images along edges of its finite quotient tree; that
construction is NOT contradicted. It keeps its intrinsic finite graph
marks and does not prove all future access completeness. The Chebyshev
quotient rigidity of #205 and escaping-critical binary component
conjugacy of #217/#220 concern different geometric carriers, not the
direct-decoration partial pre-root dynamics. #190/#200 address least
carrier and separated remainders. FINITE_EXACT_CANTOR_ENCODING_OBSTRUCTION
requires injective enumeration; the new no-go eliminates every
nonconstant finite clustering, even without any pairwise-distinctness
requirement. In addition it proves exact label saturation in every
prefix and every end, and a localized first collision certificate for
a missing label. This is an obstruction on the source-defined physical
rooted package and not a claim of a new global theorem on all virtual
molecule stages.

## Dependencies

- TREE_NERVE_FULLNESS and TOPOLOGY_REPLICATION_NO_GO: closed direct
  prerequisites of H1 (eligibility; their conclusions are not assumed
  to construct the native package).
- DIRECT_DECORATION_PULLBACK_COMPACTIFICATION (proved): actual P, K_0,
  inverse branches, word cylinder and end definitions and pre-root
  shift; KL_DECORATION_ESCAPE_PUZZLE (imported) and
  FIRST_DECORATION_SCALE_ESCAPE_ATLAS (proved) give the source geometry.
- Mathlib compactness, connectedness, finite set cardinality and the
  already compiled LoopsLeastCarrier.directed_carrier_preconnected
  and LoopsStationaryGeometricFibers.preconnected_finite_subsingleton.
  These are used as Lean theorems, not assumed physical conclusions.
- FINITE_EXACT_CANTOR_ENCODING_OBSTRUCTION (proved) is prior comparison,
  not a premise in the new proof.

No open obligation is assumed.

## Boundary

This is a route obstruction, not a universal failure of H1. A finite
tree can contain infinitely many distinct points along its edges, and
the proof does not require or exclude that possibility. A finite
horizon need not contain all finite-word returns; its restricted
partial arrows can evade the global factor theorem, but the missing
prefix-label theorem is a precise test for a proposed finite horizon
that includes the indicated shifts. The root-guard budget theorem is
strictly finite: both offending occurrences have depth at most N, if
the N-step branch chain is demanded and its root label is protected. A successful extraction can keep
a nonfinite coordinate or memory along edges, restrict to justified
proof-used demands, or carry an actual relation rather than a
deterministic finite vertex action. It must still construct universal
atomic/access incidence, compatible partial cellular dynamics and
the higher virtual-scale carrier. No width, collar, MLC, or ledger
closure claim.

No local Lean executable or network checkout is available; the
unchanged repository weighted CI and contribution intake are the
verification of record. The actual contribute.py show command is
executed by check_target.py in CI. No research_updates rows, ledger
status records or workflows were modified. Human review: none.

## Attribution

OpenAI ChatGPT (GPT-6.2). The actual Kahn–Lyubich puzzle and archive's
proved rooted-end compactification are credited as inputs. No
worldwide mathematical priority claim.
