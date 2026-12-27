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
3. For nested sets a weaker condition than (S) is enough: for infinitely many \(n\) there is some \(m\), which may depend on \(n\), with \(\operatorname{diam} C_m\le K\,r_n\).

**The bound (S) is the hard dynamical input. It is a hypothesis here. Neither (S) nor its weaker form is proved for any puzzle piece, renormalization domain or parameter piece. `H4_RIGIDITY` stays open.**

## Evidence

All theorems are in [DisjointDiscShrinking.lean](../../formalization/weighted/DisjointDiscShrinking.lean). Parts 1 and 2, with every hypothesis written out, are `tendsto_diam_of_frequently_bounded_shape`. Part 3 is `tendsto_diam_of_room`.

1. **Area.** Disjoint discs inside a disc of radius \(R\) satisfy \(\sum r_n^2\le R^2\) (`sum_sq_radius_le`), so only finitely many radii exceed a given bound (`finite_large_radius`). At most \((KR/\varepsilon)^2\) of the sets in (S) have diameter at least \(\varepsilon\) (`card_mul_sq_le`, `finite_large_diam`). This gives part 1 (`tendsto_diam_along`, and `tendsto_diam_cofinite` for any index set). For nested sets one small set makes all later ones small, which gives parts 2 and 3 (`tendsto_diam_of_antitone`, `subsingleton_iInter_of_tendsto`).
2. **Both inputs are needed.** `shape_bound_needed` gives nested bounded sets with pairwise disjoint discs whose diameters do not tend to zero, because (S) fails. `disjoint_discs_needed` does the same with (S) true at every level and the discs not disjoint.
3. **Disjoint discs are the exact second input.** Let the sets be nested and bounded, and let infinitely many of them contain a disc satisfying (S), disjoint or not. Then the diameters tend to zero if and only if infinitely many of these levels carry pairwise disjoint discs of a quarter of the radius (`exists_disc_avoiding`, `exists_boundedShape_of_tendsto`, `tendsto_diam_iff_exists_disjoint_discs`).
4. **Room around the next set is enough.** By part 3 it is enough that infinitely many rings \(C_n\setminus C_{n+1}\) contain a disc of radius at least \(\operatorname{diam}(C_{n+1})/K\) (`tendsto_diam_of_room_around_next`). Such discs are disjoint automatically (`pairwiseDisjoint_of_subset_sdiff`), and nothing is asked about the shape of \(C_n\).
5. **Areas instead of discs.** For nested measurable sets it is enough that \(\sum_n \operatorname{area}(C_n\setminus C_{n+1})/(\operatorname{diam}C_{m(n)})^2=\infty\) for some choice of indices \(m(n)\), for example \(m(n)=n+1\) (`tendsto_diam_of_not_summable_area`). If \(\operatorname{area}(C_n\setminus C_{n+1})\ge c\,(\operatorname{diam}C_{n+1})^2\) with \(c>0\) at \(k+1\) levels, then after the last of these levels \((\operatorname{diam}C_n)^2\le \operatorname{area}(C_0)/(c\,(1+c/\pi)^k)\) (`diam_sq_le_geometric`). A disc as in step 4 gives \(c=\pi/K^2\) (`area_bound_of_disc`).
6. **Link to the ledger row.** Let nested bounded pieces have traces on the Mandelbrot set that are connected neighborhoods of one parameter, and let the diameters of the pieces tend to zero. Then the traces are a neighborhood basis at that parameter with diameters tending to zero, and the pieces meet only there (`connected_basis_of_tendsto_diam`, `connected_basis_of_boundedShape`).

`exists_shrinking_model` shows that the hypotheses can be met: round discs of radius \(2^{-n}\) with \(K=8\).

To compile it: `(cd formalization/weighted && lake build DisjointDiscShrinking)`. The Lean workflows also check the axioms.

## Dependencies

No ledger row and no outside theorem beyond Mathlib's measure theory and topology. The file imports this archive's `QuadraticTwinMLC`, and only the two theorems in step 6 use it, for the Mandelbrot set.

## Boundary

To get the conclusion of `H4_RIGIDITY` at a parameter from this file, these inputs are still needed. None is proved here:

- nested bounded parameter pieces around the parameter whose traces on the Mandelbrot set are connected neighborhoods of it;
- for these pieces, (S) or one of the weaker conditions in steps 4 and 5;
- disjoint discs, if (S) is used with discs that do not lie in the rings.

The hypothesis on controlled marked towers is not formalized. Nothing here says that such towers give any of these conditions.

Not formalized: suppose that at infinitely many levels \(C_{n+1}\subset C_n\) are closed topological discs and the ring between them is an annulus whose modulus is at least a fixed positive number. Then Teichmüller's modulus theorem gives the disc that step 4 asks for. In that case the proved row `SERIAL_ANNULUS_SINGLETON_BRIDGE` already gives the conclusion, so this note adds nothing about annuli of definite modulus.

The constants are not optimal. No ledger status should change.

## Attribution

Comparing areas of disjoint discs is a standard packing argument, and no novelty is claimed for it. Steps 4 and 5 play the part that a divergent sum of moduli plays for nested annuli, a classical method that rests on Grötzsch's inequality. Results about moduli are named only for comparison and are not used. The Mandelbrot set comes from this archive's `QuadraticTwinMLC`.
