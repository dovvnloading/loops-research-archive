---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="fast-satellites-exist-20261227"></a>

# Parameters with fast satellite steps exist, and have small neighborhoods

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set and \(f_c(z)=z^2+c\). There is a parameter \(c\in\mathcal M\) such that

1. for every \(0<\varepsilon\le1\) there are \(P,q\ge1\) with
\[12P\left(\frac{360\,D}{\varepsilon}\right)^{D}<q,\qquad D=P\,2^{P-1},\]
and a ray of exact period \(q\) under \(f_c^P\) that lands at a repelling point fixed by \(f_c^P\),
2. \(f_c\) has no attracting cycle, and
3. \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.

There is no hypothesis. The packet `fast_satellites_20261227` proved that 1 implies 3, and left open whether any parameter satisfies 1.

## Evidence

The theorem is `exists_fastSatellite` in [FastSatelliteParameters.lean](../../formalization/weighted/FastSatelliteParameters.lean). It rests on [AttractingParameters.lean](../../formalization/weighted/AttractingParameters.lean).

**Attracting cycles.**

- *An attracting cycle attracts the critical point* (`critical_tendsto`). If not, the inverse branches of all iterates that fix an attracting point \(y\) extend to one disc around \(y\). They stay bounded, but their derivatives at \(y\) are \(\mu^{-j}\) with \(|\mu|<1\).
- *So the parameter is in \(\mathcal M\), and there is one attracting cycle only.*
- *The multiplier takes every value* (`exists_multiplier_in_component`). Let \(H\) be a component of the open set of parameters for which \(f_c^n\) has an attracting fixed point. The set of multipliers that occur on \(H\) is open in the unit disc, because the parameters with a given multiplier are the roots of a polynomial that depends continuously on it (`exists_near_multiplier`). It is closed in the unit disc by compactness.
- *No multiplier one on \(H\)* (`attr_disjoint_tangent`). Otherwise a small change of the parameter would give two attracting cycles.

**One step.** Let \(z\) be fixed by \(f_c^n\) with multiplier a primitive \(r\)-th root of unity \(\zeta\).

- Close to \(c\) there is a parameter where the multiplier is \(\zeta e^{u}\) with \(u>0\) small. Then \(f^{nr}\) has the multiplier \(1+t\) there, with \(t>0\) small.
- For the points fixed by an iterate, \(\sum1/(\lambda-1)=0\) (`sum_inv_multiplier`). The term \(1/t\) can only be balanced by a multiplier of modulus less than one. So there is an attracting cycle, and the parameter is in \(\mathcal M\) (`exists_attracting_of_near_one`).
- By `RepellingLanding` a periodic ray lands at the repelling point. Let \(q\) be its period under \(f^n\). The multiplier inequality gives \((\zeta e^u)^q=e^\beta\) with \(|\beta|^2\le 2\pi n\log2\cdot q\,u\). If \(q<r\), then \(\zeta^q\ne1\) and this fails for small \(u\). So \(q\) is at least any prescribed \(Q\le r\) (`exists_fast_near`).

**The nest.** A stage is an open part \(W\) of \(\mathcal M\) around a parameter with an attracting cycle, whose boundary consists of parameters with a multiplier one. By the last fact on \(H\), the closure of \(H\) lies in the closure of \(W\). Choose a point of the closure of \(H\) in \(W\) where the multiplier is a root of unity of very high order. The step above and `exists_small_piece` give a new stage whose closure lies in \(W\), on which the satellite step is as fast as prescribed (`Stage.next`). A point in all stages of a nested sequence has property 1. It has no attracting cycle, because a component \(H\) would have to fit into arbitrarily small stages (`not_attr_of_fastSatellite`).

`MandelbrotFibers` and `FastSatellites` get two sharper versions of statements they already had: `IsPiece.exists_connected_boundary` and `exists_small_piece`. The old statements are kept and follow from them.

To compile it: `(cd formalization/weighted && lake build FastSatelliteParameters)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `FastSatellites`, `RepellingLanding`, `MandelbrotFibers`, `LimbEstimate` and `QuadraticPeriodicMotion`.

## Boundary

- The theorem gives the existence of such parameters. It does not name one, and does not say how many there are.
- That these parameters are infinitely renormalizable is expected, but it is not proved or claimed. No small copy of \(\mathcal M\) is constructed.
- Satellite steps with unbounded but slower growth, bounded ratios, and primitive copies are not covered. Bound (S) of `copy_shape_route_20261227` is not proved for any copy.
- Yoccoz's theorem, `H4_RIGIDITY` and MLC stay open.

## Attribution

The statements in the first part go back to Pierre Fatou, and to Adrien Douady and John Hubbard. That very fast satellite growth makes the Mandelbrot set locally connected at the parameter is known from the work of Genadi Levin, named here from memory and not consulted. The proofs were written for this archive, and no other formalization was used.
