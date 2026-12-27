---
ledger: MLC
result: partial
ai: with AI assistance
human_review: none
---

<a id="mandelbrot-standard-form-20261226"></a>

# Three equivalent forms of MLC for this archive's Mandelbrot set

Ledger statement being addressed:

> The Mandelbrot set is locally connected.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, `QuadraticTwinMLC.mandelbrot`. These statements are equivalent:

1. \(\mathcal M\) is locally connected.
2. The set of all \(c\in\mathbb C\) for which the orbit of \(0\) under \(z\mapsto z^2+c\) is bounded, written with Mathlib's iteration and boundedness, is locally connected.
3. Every \(c\in\mathcal M\) has connected relative neighborhoods whose diameters tend to zero.

None of the three is proved here. **MLC stays open in this archive.**

## Evidence

All theorems are in [MandelbrotStandardForm.lean](../../formalization/weighted/MandelbrotStandardForm.lean).

1. **Same set.** `orbit_eq_iterate` identifies the archive's recursive orbit with iteration. `mem_mandelbrot_iff` and `mandelbrot_eq_bounded_orbit` then identify the two sets, and `locallyConnectedSpace_iff_bounded_orbit` gives 1 ⟺ 2.
2. **From 1 to 3.** `exists_shrinking_connected_basis_of` gives more than 3: the neighborhoods are also open, decreasing and a neighborhood basis. `locallyConnectedAt_of` gives the conclusion of `QuadraticTwinMLC.locallyConnectedAt_of_twin` at every parameter.
3. **From 3 to 1.** `exists_connected_nhds_subset_of_shrinking` works at one parameter at a time. It uses that \(\mathcal M\) is compact. `locallyConnectedSpace_iff_shrinking_connected_nhds` combines both directions.

How this maps to the ledger:

| Row | Place in the equivalence |
| --- | --- |
| `MLC` | Statement 1. Proving any one of the three forms closes the row. |
| `H4_RIGIDITY` | Its conclusion is statement 3 at the parameters it covers. Its hypothesis on marked towers is not formalized here. |
| `YOCCOZ` | MLC at parameters that are not infinitely renormalizable, which H4 does not treat. The one-parameter theorem in step 3 lets the two cases be combined. |
| `H1_MARKED_CONSTRUCTION`, `MBTT`, `H3_COERCIVITY` | Inputs to H4. They have no counterpart in this file. |

To compile it: `(cd formalization/weighted && lake build MandelbrotStandardForm)`. The Lean workflows also check the axioms.

## Dependencies

No ledger row and no outside theorem beyond Mathlib's general topology. The file imports this archive's `QuadraticTwinMLC`, which supplies the set and its compactness.

## Boundary

This is a translation between statements. It proves local connectivity at no parameter, and it proves none of H1 to H4. No ledger status should change.

## Attribution

The set, its compactness and the pointwise form come from this archive's `QuadraticTwinMLC` and `QuadraticEscape`.
