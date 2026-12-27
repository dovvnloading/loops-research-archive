---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="component-edges-20261227"></a>

# Small neighborhoods at the edges of hyperbolic components

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, \(f_c(z)=z^2+c\), \(c\in\mathcal M\) and \(P\ge1\). Suppose that \(f_c^P\) has a fixed point whose multiplier \(\mu\) satisfies \(|\mu|\le1\) and \(\mu^k\ne1\) for every \(k\ge1\). Then \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.

There is no other hypothesis. If \(|\mu|<1\), then \(c\) is an interior point of \(\mathcal M\) and this is easy. The content is the case \(|\mu|=1\). In classical terms these are the points on the edge of a hyperbolic component where the multiplier is not a root of unity. Such parameters exist: for every such \(\mu\) there is one in the closure of every component of the set of parameters for which \(f_c^P\) has an attracting fixed point.

How this serves the row: a complete proof of MLC needs small connected neighborhoods at every parameter. The row H4 is about infinitely renormalizable parameters, and the points treated here are not of that kind. They were listed as open in `portrait_rigidity_20261227`, because no finite cut separates them from the component next to them.

## Evidence

The theorems are `shrinking_connected_nhds_of_nonrepelling` and `exists_edge_parameter` in [ComponentEdges.lean](../../formalization/weighted/ComponentEdges.lean).

Let \(y(c)\) be the continuation of the fixed point near \(c_0\) and \(\lambda(c)\) its multiplier.

1. **All rays at one point turn at the same rate** (`rate_unique`). Let two periodic rays land at a repelling point. Along each of them a logarithm of the distance to the point moves by a fixed amount \(\beta\) over a period. If the two amounts were not in proportion to the periods, the two curves would meet, by a version of the Poincaré–Miranda theorem in the plane (`exists_zero_of_sides`). But different rays are disjoint.
2. **A root of unity for each repelling point** (`Rooted`). Let a ray of exact period \(q\) under \(f_c^P\) land at \(y(c)\), with the amount \(\beta\). Then \(\omega=\lambda e^{-\beta/q}\) is a \(q\)-th root of unity, by `FastSatellites`. By step 1 it does not depend on the ray. It is locally constant in \(c\), so it is constant on connected subsets of \(\mathcal M\) where \(|\lambda|>1\) (`rooted_constant`).
3. **It is close to the multiplier in two ways.** First, \(|\lambda-\omega|\le12P/q\) if \(q\ge6P\). Second, \(|\beta/q|^2\le2\pi P\log2\,\log|\lambda|\) (`Rooted.near_circle`).
4. **Repelling pieces are small** (`exists_small_pieces`). Let \(S\subset\mathcal M\) be connected with \(|\lambda|>1\) on \(S\), and let \(S\) contain a parameter very close to \(c_0\). By the second estimate \(\omega\) is close to \(\mu\) there. Since no power of \(\mu\) is one, the order of \(\omega\) is at least any prescribed \(Q\). By step 2 this holds on all of \(S\), so every ray that lands at \(y(c)\), \(c\in S\), has \(q\ge Q\). The first estimate puts \(\lambda\) within \(12P/Q\) of \(\omega\) on all of \(S\), and then \(S\) is small, by the polynomial estimate of `FastSatellites`.
5. **The other side is connected.** Near \(c_0\) the set \(|\lambda|\le1\) has arbitrarily small neighborhoods in which it is connected, by the local form \(\lambda=\mu+w^l\) of a holomorphic function (`exists_connected_side`). It lies in \(\mathcal M\), because attracting cycles do.
6. **Joining the two.** Let \(c\in\mathcal M\) be close to \(c_0\) with \(|\lambda(c)|>1\). Because \(\mathcal M\) is connected, \(c\) is joined inside \(\mathcal M\) to a parameter with \(|\lambda|=1\) by a connected set on which \(|\lambda|>1\) otherwise (`exists_connected_to_boundary`, `exists_bridge`). By step 4 that set is small. The neighborhood is the set in step 5 together with all these small sets.

To compile it: `(cd formalization/weighted && lake build ComponentEdges)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `MandelbrotConnected`, `LimbEstimate`, `RepellingLanding`, `FastSatellites`, `AttractingParameters` and `QuadraticPeriodicMotion`.

## Boundary

- **Edge points where the multiplier is a root of unity are not covered.** These are the points where satellite components touch, and the cusps. Step 4 fails there, because \(\omega\) can be equal to \(\mu\) on a large set.
- Nothing is proved about parameters that lie on no edge: no small copy of \(\mathcal M\) is constructed, bound (S) of `copy_shape_route_20261227` is not proved for any copy, and Yoccoz's theorem is not proved.
- `H4_RIGIDITY` and MLC stay open.

## Attribution

That the Mandelbrot set is locally connected at the edge points of hyperbolic components is classical and goes back to Jean-Christophe Yoccoz and John Hubbard. The inequality in step 3 is due to Christian Pommerenke, Genadi Levin and Jean-Christophe Yoccoz. These names are given from memory and no source was consulted. The proof was written for this archive, and no other formalization was used.
