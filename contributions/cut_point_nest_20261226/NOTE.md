---
ledger: H4_RIGIDITY
result: partial
ai: with AI assistance
human_review: none
---

<a id="cut-point-nest-20261226"></a>

# From a nest of small copies to connected neighborhoods

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

**General theorem.** Let \(X\) be a compact connected Hausdorff space and \(c\in X\). Let \(C_0\supseteq C_1\supseteq\cdots\) be compact sets that contain \(c\), with \(\bigcap_n C_n=\{c\}\). Suppose that for every \(n\) and every \(x\notin C_n\) there is a point \(p\), different from \(c\) and \(x\), such that \(x\) and \(c\) lie in different components of \(X\setminus\{p\}\). Then the closed connected neighborhoods of \(c\) form a neighborhood basis at \(c\).

**For the Mandelbrot set.** Let \(\mathcal M\) be this archive's Mandelbrot set and \(c\in\mathcal M\). Say that \(x\) can be *cut off* from \(c\) if there are a point \(p\ne c\) in the plane and an open set \(W\subset\mathbb C\) with \(x\in W\), \(c\notin W\) and \(\partial W\cap\mathcal M\subseteq\{p\}\). Suppose that

1. \(\mathcal M\) is connected;
2. there are sets \(C_n\) such that every \(x\in\mathcal M\setminus C_n\) can be cut off from \(c\);
3. \(c\) is the only point of \(\mathcal M\) that lies in every \(C_n\).

Then \(c\) has a decreasing sequence of closed connected relative neighborhoods in \(\mathcal M\) that is a neighborhood basis and whose diameters tend to zero. This is the conclusion of `H4_RIGIDITY` at \(c\).

**Without condition 3.** Suppose condition 1 holds, and every \(x\in\mathcal M\setminus C\) can be cut off from \(c\) for one set \(C\). Then every open set of the plane that contains \(C\) contains a closed connected relative neighborhood of \(c\).

None of the three conditions is proved here. **`H4_RIGIDITY` and MLC stay open in this archive.**

## Evidence

All theorems are in [CutPointNest.lean](../../formalization/weighted/CutPointNest.lean).

1. **Complements.** In a connected space, the complement of a component of \(X\setminus\{p\}\) is connected (`isPreconnected_compl_connectedComponentIn`).
2. **One neighborhood.** Suppose \(q\) separates \(p\) from \(c\). Then the component of \(c\) in \(X\setminus\{p\}\) is a neighborhood of \(c\) (`connectedComponentIn_mem_nhds_of_separated`). Let \(Q\) be the component of \(q\) in \(X\setminus\{p\}\). By step 1 its complement is connected. That complement contains \(p\) but not \(q\), so it lies in the component \(P\) of \(p\) in \(X\setminus\{q\}\). Since \(c\notin\overline P\), the set \(Q\) is a neighborhood of \(c\), and so it is the component of \(c\).
3. **Intersections stay connected.** Add \(p\) to the component of \(c\) in step 2. The result is closed and meets every closed connected set through \(c\) in a connected set (`isPreconnected_inter_insert`). This property passes to finite intersections (`traceNhd_inter`).
4. **Compactness.** Let \(U\) be an open set around \(c\) and \(x\notin U\). Take \(p\) that separates \(x\) from \(c\), then \(q\) that separates \(p\) from \(c\). The set in step 3 does not contain \(x\). Finitely many of these sets have their intersection inside \(U\), and that intersection is a closed connected neighborhood of \(c\) (`exists_closed_connected_nhds_subset`, `hasBasis_closed_connected_nhds_of_nest`).
5. **Local form.** If the separation is by open sets with at most one frontier point, the complements of these sets have the property in step 3 directly. Only the points outside \(U\) are then used (`exists_closed_connected_nhds_subset_of_frontier`).
6. **The Mandelbrot set.** `mandelbrot_shrinking_basis_of_nest` is the claim with conditions 1 to 3. `mandelbrot_shrinking_basis_of_trivial_fiber` is the case of a trivial fiber, and `mandelbrot_connected_nhds_subset_of_planeCuts` is the version without condition 3. `mandelbrot_shrinking_basis_of_small_diameters` replaces condition 3 by diameters of the \(C_n\) that tend to zero, and `mandelbrot_shrinking_basis_of_component_nest` uses the weaker separation by components.

Separation by components is the weakest reading of "\(p\) separates \(x\) from \(c\)". `cutPointSeparates_of_open_pieces` and `cutPointSeparates_of_frontier` show that the usual stronger readings imply it. As a check, `locallyConnectedSpace_of_cutPoints` recovers a classical fact: a compact connected Hausdorff space in which any two points are separated by a third is locally connected.

To compile it: `(cd formalization/weighted && lake build CutPointNest)`. The Lean workflows also check the axioms.

## Dependencies

The theorems use no ledger row and no outside theorem beyond Mathlib. The file imports this archive's `QuadraticTwinMLC`, which supplies \(\mathcal M\) and its compactness.

**Facts about small copies that are needed to apply them.** Let \(c\) be infinitely renormalizable, let \(\mathcal M_n\) be the small copies of \(\mathcal M\) that contain \(c\), and take \(C_n=\mathcal M_n\). The theorem then needs these four inputs and nothing else:

| Fact | Hypothesis in Lean | Status |
| --- | --- | --- |
| F0. \(\mathcal M\) is connected. | `hconn` | Theorem of Douady and Hubbard. Not formalized in this archive. |
| F1. \(c\) lies in a sequence of small copies \(\mathcal M_n\). | the sequence `C` | Known, from Douady and Hubbard's theory of small copies. Not formalized here. |
| F2. For every \(n\) and every \(x\in\mathcal M\setminus\mathcal M_n\) there is a point \(p\in\mathcal M_n\), different from \(c\), where two parameter rays land that, together with \(p\), separate \(x\) from \(c\). | `hcut` | Known, see below. Not formalized here. |
| F3. \(\bigcap_n\mathcal M_n=\{c\}\), or that the diameters of the \(\mathcal M_n\) tend to zero. | `hinter` or `hdiam` | **Open in general.** |

About F2:

- If \(x\) lies outside the wake of the copy, \(p\) is the root of the copy. Otherwise \(p\) is a tip of the copy, that is, the point of \(\mathcal M_n\) that corresponds to the landing point of a dyadic parameter ray of \(\mathcal M\).
- Roots are parabolic parameters and tips are Misiurewicz parameters. Neither kind is infinitely renormalizable, so \(p\ne c\).
- \(W\) is the side of the two rays and \(p\) that contains \(x\). Parameter rays do not meet \(\mathcal M\), so \(\partial W\cap\mathcal M=\{p\}\).

The theorems do not use that the copies are nested, closed or connected, that they are homeomorphic to \(\mathcal M\), or that the pieces of \(\mathcal M\) attached at their tips shrink. A priori bounds enter only as a possible way to prove F3.

So F3 is the only part that would have to come from `H1_MARKED_CONSTRUCTION`, `MBTT`, `H3_COERCIVITY` and rigidity. Clause UPTCR-6 in `mlc_closure_proposition.md` also asks for a nested sequence of connected relative neighborhoods of \(c\). Given F0 to F2, that sequence need not be constructed separately: it follows from F3. The archive's earlier bridge, `QuadraticMonotoneFiberTopology`, needs a continuous monotone map onto a locally connected space instead. No such map is needed here.

## Boundary

- This proves local connectivity at no parameter. It proves none of H1 to H4 and it does not prove MLC. No ledger status should change.
- F0 to F2 are quoted from memory. Their wording was not compared with the papers, and they would need a source check before a ledger row could rest on them.
- Without F3 the theorem gives less: by F0 to F2, every open set around \(\bigcap_n\mathcal M_n\) contains a connected relative neighborhood of \(c\).
- The converse is not claimed, and it fails for general spaces. Take the comb \(\{0\}\times[0,1]\,\cup\,[0,1]\times\{0\}\,\cup\,\bigcup_{n\ge1}\{1/n\}\times[0,1]\), let \(c\) be its corner, and let \(C_n\) be the part with first coordinate at most \(1/n\). The points outside \(C_n\) are separated from \(c\) by points of the base, and \(c\) has small connected neighborhoods, but \(\bigcap_n C_n\) is a whole segment.
- The neighborhoods are closed and connected. Open connected neighborhoods cannot be promised from hypotheses at one point: the infinite broom satisfies them at its limit point and has no small open connected neighborhood there.
- Connectedness of \(X\) cannot be dropped. The set \(\{0\}\cup\{1/n:n\ge1\}\) with \(c=0\) satisfies the other hypotheses.

## Attribution

The topology is classical, and none of these ideas is new here:

- The complement of a component is connected: Kuratowski.
- Components of compact Hausdorff spaces are intersections of clopen sets: taken from Mathlib.
- Step 3 is a boundary-bumping argument, an idea that goes back to Janiszewski.
- A continuum in which any two points are separated by a third is locally connected: Whyburn for metric continua, Ward for Hausdorff continua.
- Trivial fibers imply local connectivity, for compact plane sets and for the Mandelbrot set: Schleicher.
- Small copies, their roots and tips, and the landing of rational parameter rays: Douady and Hubbard. Milnor's expository account of periodic orbits and external rays and Dudko's decoration theorem describe the same picture.
- Shrinking small copies give local connectivity at infinitely renormalizable parameters: standard in the work of Douady, Hubbard, Yoccoz and Lyubich.

These names are given from memory. The Lean proofs were written for this archive, and no outside proof or code was copied. The set \(\mathcal M\) and its compactness come from `QuadraticTwinMLC`, and the diameter estimate follows `MandelbrotStandardForm`.
