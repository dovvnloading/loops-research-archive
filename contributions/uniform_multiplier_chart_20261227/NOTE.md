---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="uniform-multiplier-chart-20261227"></a>

# Satellite copies shrink, if the multiplier keeps a uniform margin

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

**This packet is conditional.** Its hypothesis is one estimate, called (M), which is not proved here.

Follow a cycle of exact period \(P\) of \(f_c(z)=z^2+c\) as \(c\) moves, and let \(\lambda(c)\) be its multiplier.

> **(M)** There are \(\delta,\rho>0\) such that \(\lambda'(c)\ne0\) for every period \(P\ge1\) and every such cycle with \(1<|\lambda(c)|<1+\rho\) and \(|\lambda(c)-1|\ge\delta\).

The point is that \(\rho\) does not depend on \(P\). For \(|\lambda|\le1\), \(\lambda\ne1\) the derivative is never zero, by `multiplier_transversality_20261227`.

**Theorem, assuming (M).** There is a constant \(C\), depending on \(\rho\) only, such that the following holds. Let \(c\in\mathcal M\), and suppose that for arbitrarily large \(P\) there is a repelling cycle of exact period \(P\) that is attached to a root of unity \(\omega\) of order at least \(CP\) with \(|\omega-1|\ge\delta+\rho\). Then \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.

"Attached" is meant as in `component_edges_20261227`: \(\omega=\lambda e^{-\beta/q}\), where \(q\) is the period under \(f_c^P\) of a ray that lands at the cycle, and \(\beta\) is its drift. In classical terms \(c\) lies in infinitely many satellite copies, where the ratio of periods is at least a constant times the period before, and the angle of attachment stays away from zero.

How this serves the row: it replaces the shape bound (S) of `copy_shape_route_20261227` for these copies by the single statement (M). The packet `fast_satellites_20261227` has no hypothesis, but needs a ratio that grows much faster than exponentially in \(P\). Under (M) the condition is linear in \(P\).

## Evidence

The theorem is `shrinking_connected_nhds_of_margin` in [UniformMultiplierChart.lean](../../formalization/weighted/UniformMultiplierChart.lean). (M) is `Margin δ ρ`.

1. **One chart for a connected set of cycles** (`NoStall.exists_chart`). Fix \(\xi\) with \(|\xi|=1\), \(|\xi-1|\ge\delta+\rho\). The pairs \((c,z)\), where \(z\) has exact period \(P\) and multiplier in the closed disc \(\overline D(\xi,\rho)\), form a compact set. By (M) the multiplier is a local homeomorphism from it over the open disc, hence a covering. The disc is simply connected. So for a connected set of such pairs there is one holomorphic \(\psi\) on \(D(\xi,\rho)\) with \(\psi(\lambda)=c\) on the set.
2. **Areas tend to zero, without hypothesis** (`finite_large_attrExact`). The sets of parameters with an attracting cycle of exact period \(P\) are disjoint for different \(P\) and lie in a bounded set. The function \(\psi\) maps the part of the disc inside the unit circle to the set for \(P\).
3. **From area to size, without hypothesis** (`nearly_constant`). Let \(\psi\) be holomorphic and bounded by 4 on \(D(\xi,\rho)\). If the image of the part inside the unit circle has a small area, then \(\psi'\) is small there. By Hadamard's three lines theorem \(\psi\) is then nearly constant on \(D(\xi,\rho/16)\). It is not needed that \(\psi\) is injective.
4. **Satellite steps give such sets** (`attachedCurve.exists_connected`). Consider the repelling cycles over \(\mathcal M\) that are attached to \(\omega\). Their multiplier is within \(12P/\operatorname{ord}\omega\) of \(\omega\). Limits of such cycles that are no longer repelling have multiplier exactly \(\omega\), so there are finitely many. An open and closed part without any of these limits would cover all of \(\mathcal M\), also \(c=0\), which is impossible. So the component of the given cycle in the closure is open there, and its parameters fill a neighborhood of \(c\) in \(\mathcal M\).

To compile it: `(cd formalization/weighted && lake build UniformMultiplierChart)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

**Hypothesis:** (M). It follows from results stated in the literature named below and is not proved in this archive.

No ledger row. From this archive: `MultiplierTransversality`, `ComponentEdges`, `FastSatellites`, `AttractingParameters` and `QuadraticPeriodicMotion`.

## Boundary

- **(M) is not proved here, so no parameter is settled by this packet.** It must not be counted toward `H4_RIGIDITY` or MLC until (M) is proved.
- Even with (M), satellite steps with unbounded but slower ratios are not covered, nor are steps whose angles tend to zero, bounded ratios, or primitive copies. Each needs its own estimate.
- `H4_RIGIDITY` and MLC stay open.

## Attribution

A stronger form of (M), with univalent charts, and its use for satellite copies are due to Manvir Jaswal, *Nearly neutral cycles of unicritical polynomials* (2026 preprint). The reduction to (M) above was written for this archive, and no other formalization was used.
