---
ledger: H4_RIGIDITY
result: partial
ai: with AI assistance
human_review: none
---

<a id="cutpoint-separation-20261226"></a>

# A trivial-fiber theorem, with its separation hypothesis proved at the parameter -2

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

**Theorem.** Let \(X\) be a compact connected space and \(c\in X\). Suppose that for every \(x\ne c\) there are a point \(p\) different from \(c\) and \(x\), and disjoint open sets \(U\ni c\) and \(V\ni x\) with \(X\setminus\{p\}=U\cup V\). Then \(c\) has a basis of connected neighborhoods. No Hausdorff hypothesis is needed.

**Application.** Let \(\mathcal M\) be this archive's Mandelbrot set, `QuadraticTwinMLC.mandelbrot`. If \(\mathcal M\) is connected and \(c\in\mathcal M\) satisfies the hypothesis of the theorem, then \(c\) has a decreasing neighborhood basis of connected sets whose diameters tend to zero.

**The parameter \(-2\).** Here the separation hypothesis is proved, with no assumption on \(\mathcal M\). Arbitrarily close to \(-2\) there are real \(p>-2\) for which the vertical line through \(p\) meets \(\mathcal M\) only at \(p\). So at \(-2\) the conclusion depends only on connectedness of \(\mathcal M\).

This supplies the theorem named in the last clause of `H4_RIGIDITY`. It does not supply the marked towers, or the separation at any infinitely renormalizable parameter. **H4 and MLC stay open in this archive.**

## Evidence

All theorems are in [CutpointSeparation.lean](../../formalization/weighted/CutpointSeparation.lean).

1. **Cutting keeps connectedness.** Let \(P\) be a set whose complement is a disjoint union of open sets \(U\) and \(V\). If \(C\) and \(C\cap P\) are preconnected, then so is \(C\setminus V\) (`isPreconnected_inter_compl`). When \(P\) is a point the condition on \(C\cap P\) always holds.
2. **The theorem.** `exists_connected_nhds_subset` takes a finite subcover of the complement of a neighborhood and applies step 1 finitely often. `hasBasis_connected_nhds` is the basis form. `exists_connected_nhds_subset_of_cuts` allows cutting sets larger than a point, if each one meets every finite stage in a preconnected set. `separated_iff_cutFiber_eq` restates the hypothesis: the fiber of \(c\), meaning the points that no single point separates from \(c\), is \(\{c\}\).
3. **The Mandelbrot set.** `mandelbrot_shrinking_connected_nhds` has two hypotheses, `hconn` (connectedness) and `Separated c`.
4. **Separation at \(-2\)** is `separated_neg_two`. It rests on three facts.
   - `exists_real_parameter`: by the intermediate value theorem there are real \(p>-2\) close to \(-2\) whose critical orbit has absolute value at least \(19/20\) at every time from 1 on.
   - `eventually_escape_off_real_line`: under \(z^2-2\) only the points of \([-2,2]\) have bounded orbits. By continuity of the escape rate and compactness, for \(c\) near \(-2\) every \(z\) with \(|z|\le 3\) and \(|\operatorname{Im}z|\ge 1/20\) escapes under \(z^2+c\).
   - `exists_orbit_off_real_line`: if \(\operatorname{Re}c=p\) and \(\operatorname{Im}c\) is small but not zero, then along the critical orbit of \(c\) the imaginary part grows by a factor of at least \(3/2\) per step until it reaches \(1/20\) in absolute value. Such a \(c\) escapes, which gives `exists_vertical_cut`.

How this maps to the clauses of the row:

| Clause of `H4_RIGIDITY` | Here |
| --- | --- |
| a precisely applicable trivial-fiber theorem | Proved, steps 1 to 3. |
| connected relative parameter neighborhoods forming a basis, diameters tending to zero | The conclusion of step 3, under its two hypotheses. |
| controlled marked towers | Not formalized and not used. |

To compile it: `(cd formalization/weighted && lake build CutpointSeparation)`. The Lean workflows also check the axioms.

## Dependencies

- No open ledger row.
- Connectedness of \(\mathcal M\) is the explicit hypothesis `hconn`. It is a theorem of Douady and Hubbard that this archive does not formalize. `separated_neg_two` does not use it.
- From this archive: `QuadraticTwinMLC` (the set and its compactness), `QuadraticEscape` (the escape rate, its joint continuity and its zero set) and `ChebyshevFibers` (bounded orbits of \(z^2-2\)). Everything else is Mathlib.

## Boundary

- **Missing step for H4.** At an infinitely renormalizable parameter \(c\), prove `Separated c`, or the weaker hypothesis of `exists_connected_nhds_subset_of_cuts`. Nothing here produces cut points from a marked tower, and that is the hard part of the row.
- The parameter \(-2\) is not infinitely renormalizable. Local connectivity there is classical and lies in the scope of the imported row `YOCCOZ`.
- The hypothesis cannot hold at every parameter. `not_separated_of_mem_uncut` shows that it fails inside any set that no single point cuts, such as a disk contained in \(\mathcal M\).
- The neighborhoods are connected. They are not claimed to be open.
- No ledger status should change.

## Attribution

Fibers of the Mandelbrot set, and the principle that a trivial fiber gives local connectivity, are due to Dierk Schleicher. The theory of cut points goes back to G. T. Whyburn. Connectedness of the Mandelbrot set is due to Adrien Douady and John H. Hubbard. Its local connectivity at parameters that are not infinitely renormalizable is due to Jean-Christophe Yoccoz.

The separation at \(-2\) also follows from the classical theory of parameter rays. The elementary proof given here was written for this archive, and no other formalization was used.
