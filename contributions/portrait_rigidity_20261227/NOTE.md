---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="portrait-rigidity-20261227"></a>

# Small connected neighborhoods from periodic rays

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set and \(f_c(z)=z^2+c\). Call a parameter *tangent* for the period \(n\) if \(f_c^n\) has a fixed point of multiplier \(1\). Say that periodic rays *tell \(c\) and \(x\) apart* if for some \(n\ge1\), for which neither is tangent, there are two rays of period \(n\) that land together for one of \(c,x\) and not for the other. The *class* of \(c\) is the set of \(x\in\mathcal M\) that periodic rays do not tell apart from \(c\).

1. **Proved.** For each \(n\) there are only finitely many tangent parameters. If periodic rays tell \(c\) and \(x\) apart, then a finite set of parameters without \(c\) cuts \(x\) from \(c\) in \(\mathcal M\).
2. **Conditional.** If the class of \(c\) is \(\{c\}\), then \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.
3. **Proved, and it limits the method.** A connected subset of \(\mathcal M\) that contains \(c\) and no tangent parameter, for any period, lies in the class of \(c\).

How this maps to the row: statement 2 is a trivial-fiber theorem in the sense of the row, and it applies to this archive's set. Its hypothesis is an input that the archive does not have at any parameter.

| Step of the row | Status here |
| --- | --- |
| \(\mathcal M\) is connected | Proved, `MandelbrotConnected`. |
| Periodic rays land, and landing persists | Proved, `PeriodicRayLanding` and `FirstMandelbrotCut`. |
| Different landing patterns give finite cuts | Proved here, statement 1. |
| Finite cuts give shrinking connected neighborhoods | Proved here, inside statement 2. |
| The class of \(c\) is one point | **Not proved.** For an infinitely renormalizable \(c\) this says that the small copies around \(c\) shrink to \(c\). |

## Evidence

The theorems are `tangent_finite`, `finiteCut_of_toldApart`, `shrinking_connected_nhds_of_portraitClass` and `connected_subset_portraitClass` in [PortraitRigidity.lean](../../formalization/weighted/PortraitRigidity.lean).

1. **Finitely many tangent parameters** (`tangent_finite`). \(f_c^n(z)-z\) is a monic polynomial in \(z\) with coefficients in \(\mathbb C[c]\). The resultant with its derivative is a polynomial \(D_n(c)\) that vanishes exactly at the tangent parameters. For \(c=0\) the polynomial is \(z^{2^n}-z\), which has no multiple root. So \(D_n\ne0\).
2. **A finite cut** (`finiteCut_of_toldApart`). Away from the finite set \(A\) of tangent parameters, whether two given rays of period \(n\) land together is locally constant. That is proved in the packet on the first cut. So \(\mathcal M\setminus A\) is the disjoint union of the open set where it is as for \(c\) and the open set where it is as for \(x\).
3. **From finite cuts to neighborhoods** (`exists_connected_nhds_of_finiteCut`). Let \(O\) be a neighborhood of \(c\).
   - By compactness finitely many cuts give an open set \(W\ni c\) with \(\overline W\subset O\) and \(\overline W\setminus W\) finite.
   - If \(\overline W\ne W\), every component of \(\overline W\) meets \(\overline W\setminus W\). Otherwise a relatively clopen piece of \(\overline W\) inside \(W\) would be clopen in the connected space (`component_meets_boundary`).
   - So \(\overline W\) has finitely many components, and the one that contains \(c\) is a neighborhood of \(c\).
4. **The limit** (`connected_subset_portraitClass`). On a connected set without tangent parameters no landing pattern changes.

To compile it: `(cd formalization/weighted && lake build PortraitRigidity)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `FirstMandelbrotCut`, whose packet comes before this one, `MandelbrotConnected`, and `exists_shrinking_connected_nhds` of `CutpointSeparation`. From Mathlib: resultants, and components of compact Hausdorff spaces as intersections of clopen sets.

## Boundary

- It is not shown for any parameter that its class is a single point. For infinitely renormalizable parameters that is the heart of the conjecture, not a remaining detail.
- For the other parameters outside the closures of hyperbolic components it is a theorem of Jean-Christophe Yoccoz, which this archive cites and does not prove.
- `H4_RIGIDITY` and MLC stay open.
- The input fails at parameters inside a hyperbolic component, and at boundary points of one. Local connectivity there needs other arguments: it is trivial at interior points of \(\mathcal M\).
- Statement 3 shows that more cuts of the same kind cannot supply the input. It has to come from estimates on the small copies.
- The reading of the last table row for infinitely renormalizable \(c\) is the classical picture and is not formalized here. This archive has no construction of the small copies as subsets of \(\mathcal M\).

## Attribution

Fibers of \(\mathcal M\), and the principle that a trivial fiber gives local connectivity, are due to Dierk Schleicher; the description of \(\mathcal M\) by landing patterns is due to Adrien Douady and John H. Hubbard. The proofs were written for this archive. No other formalization was used.
