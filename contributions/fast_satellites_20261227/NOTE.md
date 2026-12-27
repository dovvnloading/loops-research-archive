---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="fast-satellites-20261227"></a>

# Small neighborhoods where the satellite periods grow fast

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, \(f_c(z)=z^2+c\) and \(c\in\mathcal M\). Suppose that for every \(0<\varepsilon\le1\) there are \(P,q\ge1\) and a ray of \(f_c\) such that

- the ray has exact period \(q\) under \(f_c^P\),
- it lands at a repelling point fixed by \(f_c^P\), and
- with \(D=P\,2^{P-1}\),

\[12P\left(\frac{360\,D}{\varepsilon}\right)^{D}<q.\tag{F}\]

**Then** \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.

There is also a version for a single \(\varepsilon\): one ray with (F) already gives a connected neighborhood of \(c\) in \(\mathcal M\) that lies within \(\varepsilon\) of \(c\).

In the plan of PR 376 this belongs to step R2, for satellite copies whose ratios of periods are not only unbounded but grow very fast along a subsequence. The copies themselves are not constructed. The neighborhoods are cut out by rays directly.

## Evidence

The theorems are `shrinking_connected_nhds_of_fastSatellite` and `exists_small_connected_nhds` in [FastSatellites.lean](../../formalization/weighted/FastSatellites.lean).

1. **The multiplier is close to a root of unity.** Let \(\lambda\) be the multiplier of the landing point \(y\) under \(f_c^P\). The \(q\) images of the ray under \(f_c^P\) land at \(y\) too. The multiplier inequality of `LimbEstimate`, applied to them, gives \(\lambda^q=e^\beta\) with \(|\beta|\le 6P\). So \(|\lambda-\omega|\le 12P/q\) with \(\omega=\lambda e^{-\beta/q}\) and \(\omega^q=1\) (`multiplier_near_satellite_root`).
2. **The root of unity cuts out a piece.** The landing point and \(\beta\) move continuously with the parameter, so \(\omega\) is locally constant. The parameters of \(\mathcal M\) with the same \(\omega\) as \(c\) form a relatively open set. Its boundary consists of parameters with a fixed point of \(f^{Pq}\) of multiplier one, and there are finitely many of these (`isPiece_attached`). By `MandelbrotFibers` this open set contains a neighborhood of \(c\) with connected closure \(N\).
3. **A polynomial is tiny on \(N\).** The product of \(\lambda_z-\omega\) over all points \(z\) fixed by \(f_x^P\) is a polynomial in \(x\) of degree at most \(D\) (`multiplierPoly`, a resultant). By step 1 it is at most \((12P/q)\,36^{D}\) on \(N\). At \(x=0\) it has modulus at least one.
4. **So \(N\) is small.** A connected set of diameter \(d\) contains a point that is at least \(d/(2D)\) away from all roots, up to an arbitrarily small loss. There the polynomial cannot be tiny unless \(d\) is (`small_on_connected`). With (F) this gives \(|x-c|\le\varepsilon\) on \(N\).

To compile it: `(cd formalization/weighted && lake build FastSatellites)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `LimbEstimate`, `FirstMandelbrotCut`, `PortraitRigidity` and `MandelbrotFibers`, whose packets come before this one.

## Boundary

- **No parameter is shown to satisfy the hypothesis for every \(\varepsilon\).** Until that is proved, the theorem might be about no parameter at all. Constructing one needs rays that land at a given repelling point, which this archive does not have.
- (F) asks for growth far beyond "the ratios are unbounded". Satellite copies with unbounded but slower ratios are not covered. Neither are bounded ratios, nor primitive copies.
- The small copies, bound (S) of PR 376, Yoccoz's theorem, `H4_RIGIDITY` and MLC stay open.

## Attribution

Written for this archive, with no other formalization used. The inequality in step 1 is the Pommerenke-Levin-Yoccoz inequality, proved in this archive in `LimbEstimate`. That very fast satellite growth makes the Mandelbrot set locally connected at the parameter is known from the work of Genadi Levin. That work was not consulted for this proof, and is named here from memory.
