---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it combined two results of this archive and wrote this note
human_review: none
---

<a id="connected-neighborhoods-at-tip-20261227"></a>

# Connected neighborhoods at the parameter -2

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, `QuadraticTwinMLC.mandelbrot`.

1. If \(c\in\mathcal M\) and every other point of \(\mathcal M\) is cut from \(c\) by a single point of \(\mathcal M\), then \(c\) has a decreasing basis of connected relative neighborhoods whose diameters tend to zero.
2. The parameter \(-2\) has such a basis, with no hypothesis.

So at \(-2\) the conclusion of `H4_RIGIDITY` is proved, and at any other parameter the cuts are the only thing left to supply on this route.

## Evidence

[MandelbrotTip.lean](../../formalization/weighted/MandelbrotTip.lean) combines two results.

- [CutpointSeparation.lean](../../formalization/weighted/CutpointSeparation.lean), from the archive's branch `research/swarm-trivial-fiber-20261226`, which this packet brings in unchanged together with [its note](../cutpoint_separation_20261226/NOTE.md). It proves both statements under the hypothesis that \(\mathcal M\) is connected, and proves the cuts at \(-2\).
- [MandelbrotConnected.lean](../../formalization/weighted/MandelbrotConnected.lean), which proves that \(\mathcal M\) is connected.

To compile it: `(cd formalization/weighted && lake build MandelbrotTip)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. `CutpointSeparation` and `MandelbrotConnected`.

## Boundary

- The parameter \(-2\) is not infinitely renormalizable, and local connectivity there is classical. It is in the scope of the imported row `YOCCOZ`. The row `H4_RIGIDITY` is about infinitely renormalizable parameters, and nothing here supplies the cuts there.
- The hypothesis of statement 1 cannot hold inside a disc contained in \(\mathcal M\); see the note on cut-point separation.
- The neighborhoods are connected. They are not claimed to be open.
- `H4_RIGIDITY` and MLC stay open.

## Attribution

As in the notes of the two packets it combines: Dierk Schleicher for fibers and the trivial-fiber principle, Adrien Douady and John H. Hubbard for the connectedness of \(\mathcal M\), and Jean-Christophe Yoccoz for local connectivity at parameters that are not infinitely renormalizable. No other formalization was used.
