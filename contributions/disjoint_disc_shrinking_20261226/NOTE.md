---
ledger: H4_RIGIDITY
result: partial
ai: with AI assistance
human_review: none
---

<a id="disjoint-disc-shrinking-20261226"></a>

# Disjoint discs of bounded shape force diameters to zero

The ledger statement being addressed begins:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

This note treats only the words "with diameters tending to zero".

## Claim

Let the sets \(C_n\subset\mathbb C\) lie in one bounded set. Let each \(C_n\) contain an open disc \(B_n\) of radius \(r_n>0\), and let these discs be pairwise disjoint. Suppose there is a constant \(K\) with

\[
\operatorname{diam} C_n\le K\,r_n\qquad\text{for infinitely many } n. \tag{S}
\]

1. The diameters tend to zero along the \(n\) in (S).
2. If the sets are also nested, \(C_{n+1}\subset C_n\), then all diameters tend to zero and \(\bigcap_n C_n\) has at most one point.

**The bound (S) is the hard dynamical input. It is a hypothesis here and is not proved for any puzzle piece, renormalization domain or parameter piece. `H4_RIGIDITY` stays open.**

## Evidence

All theorems are in [DisjointDiscShrinking.lean](../../formalization/weighted/DisjointDiscShrinking.lean). The claim, with every hypothesis written out, is `tendsto_diam_of_frequently_bounded_shape`.

1. **Area.** Disjoint discs inside a disc of radius \(R\) satisfy \(\sum r_n^2\le R^2\) (`sum_sq_radius_le`). So at most \((KR/\varepsilon)^2\) of the sets in (S) have diameter at least \(\varepsilon\) (`card_mul_sq_le`, `finite_large_diam`). This gives part 1 (`tendsto_diam_along`, and `tendsto_diam_cofinite` for any index set). For nested sets one small set makes all later ones small, which gives part 2 (`tendsto_diam_of_antitone`, `subsingleton_iInter_of_tendsto`).
2. **Both inputs are needed.** `shape_bound_needed` gives nested bounded sets with pairwise disjoint discs whose diameters do not tend to zero, because (S) fails. `disjoint_discs_needed` does the same with (S) true at every level and the discs not disjoint.
3. **Disjoint discs are the exact second input.** Let the sets be nested and bounded, and let infinitely many of them contain a disc satisfying (S), disjoint or not. Then the diameters tend to zero if and only if infinitely many of these levels carry pairwise disjoint discs of a quarter of the radius (`exists_disc_avoiding`, `exists_boundedShape_of_tendsto`, `tendsto_diam_iff_exists_disjoint_discs`). For nested sets it is enough that each disc lies in \(C_n\setminus C_{n+1}\) (`pairwiseDisjoint_of_subset_sdiff`).
4. **An area input for nested measurable sets.** No disc and no constant is needed if \(\sum_n \operatorname{area}(C_n\setminus C_{n+1})/(\operatorname{diam}C_n)^2=\infty\) (`tendsto_diam_of_not_summable_area`). If the terms are at least \(c\), with \(0<c\le\pi\), at \(k+1\) levels, then from the last of these levels on \((\operatorname{diam}C_n)^2\le(1-c/\pi)^k\operatorname{area}(C_0)/c\) (`diam_sq_le_geometric`). A disc in \(C_n\setminus C_{n+1}\) with (S) gives \(c=\pi/K^2\) (`area_bound_of_disc`).
5. **Link to the ledger row.** Let nested bounded pieces have traces on the Mandelbrot set that are connected neighborhoods of one parameter, and let the diameters of the pieces tend to zero. Then the traces are a neighborhood basis at that parameter with diameters tending to zero, and the pieces meet only there (`connected_basis_of_tendsto_diam`, `connected_basis_of_boundedShape`).

`exists_shrinking_model` shows that the hypotheses can be met: round discs of radius \(2^{-n}\) with \(K=8\).

To compile it: `(cd formalization/weighted && lake build DisjointDiscShrinking)`. The Lean workflows also check the axioms.

## Dependencies

No ledger row and no outside theorem beyond Mathlib's measure theory and topology. The file imports this archive's `QuadraticTwinMLC`, and only the two theorems in step 5 use it, for the Mandelbrot set.

## Boundary

To get the conclusion of `H4_RIGIDITY` at a parameter from this file, these inputs are still needed. None is proved here:

- nested bounded parameter pieces around the parameter whose traces on the Mandelbrot set are connected neighborhoods of it;
- the shape bound (S) with one constant \(K\) at infinitely many levels, or the divergent area sum in step 4;
- disjoint discs at infinitely many of those levels, if (S) is used.

The hypothesis on controlled marked towers is not formalized. Nothing here says that such towers give (S). The constants are not optimal. No ledger status should change.

## Attribution

Comparing areas of disjoint discs is a standard packing argument, and no novelty is claimed for it. The area sum in step 4 plays the part that a divergent sum of moduli plays for nested annuli, a classical method that rests on Grötzsch's inequality. No result about moduli is used. The Mandelbrot set comes from this archive's `QuadraticTwinMLC`.
