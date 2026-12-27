---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="landing-ray-pairs-20261227"></a>

# Two rays with a common landing point cut the Mandelbrot set

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, `QuadraticTwinMLC.mandelbrot`, let \(\Psi:\{|w|>1\}\to\mathbb C\setminus\mathcal M\) be the inverse of its exterior map, and call \(r\mapsto\Psi(re)\), for \(|e|=1\) and \(r>1\), the ray in the direction \(e\). It lands at \(p\) if \(\Psi(re)\to p\) as \(r\to1\).

1. **Proved, with no hypothesis.** If two different rays land at the same point \(p\), then \(p\in\mathcal M\), and \(\mathcal M\setminus\{p\}\) is the disjoint union of two relatively open sets, one for each of the two sectors between the rays. Points of \(\mathcal M\) other than \(p\) that are approached from different sectors lie in different sets.
2. **Conditional.** Let \(c\in\mathcal M\). If every other \(x\in\mathcal M\) is separated from \(c\) by a pair of rays with a common landing point, then \(c\) has a decreasing basis of connected relative neighborhoods whose diameters tend to zero.

How this maps to the row: statement 2 gives the conclusion of `H4_RIGIDITY` at \(c\) from two inputs that this archive does not have.

| Input | Status here |
| --- | --- |
| Rays land in pairs at the roots of the small copies of \(\mathcal M\) around \(c\) | Not proved. Classical (Douady and Hubbard). |
| The small copies around \(c\) shrink to \(c\), so that such pairs separate every other parameter | Not proved. This is the hard part of the row. |
| Such pairs cut \(\mathcal M\) | Proved here, statement 1. |
| Cuts give small connected neighborhoods | Proved: `CutpointSeparation` and `MandelbrotConnected`. |

## Evidence

The theorems are `IsInverseMap.landing_cuts`, `cutFrom_of_rayPair` and `shrinking_connected_nhds_of_rayPairs` in [MandelbrotRays.lean](../../formalization/weighted/MandelbrotRays.lean). The map \(\Psi\) comes from [MandelbrotExterior.lean](../../formalization/weighted/MandelbrotExterior.lean). Let \(\Gamma\) be the union of the two rays and \(p\).

1. **\(\Gamma\) is closed** (`isClosed_ray`, `isClosed_rayPair`), because a ray goes to infinity at one end and to \(p\) at the other.
2. **One component has no winding** (`hasLog_of_component`). If \(a\) and \(b\) lie in one component of \(\mathbb C\setminus\Gamma\), then \((z-b)/(z-a)\) has a continuous logarithm on \(\Gamma\) that vanishes at infinity: move \(b\) to \(a\) in small steps.
3. **Across a ray there is winding** (`not_hasLog`). Let the first ray have direction \(e\). Put \(x=\Psi(2e)\), \(a=\Psi((2+i\delta)e)\) and \(b=\Psi((2-i\delta)e)\), and suppose \((z-b)/(z-a)\) has a logarithm \(\ell\) on \(\Gamma\) that vanishes at infinity.
   - Remove a short piece of the first ray around \(x\). What is left consists of two unbounded connected sets, one of them through \(p\). They stay away from \(x\), so for small \(\delta\) the quotient is close to \(1\) there. So \(\ell\) is the principal logarithm on both, and it is close to \(0\).
   - On the short piece, \(z=\Psi(te)\) and \(\Psi\) is close to an affine map. So the quotient is \((t-2+i\delta)/(t-2-i\delta)\) times a factor near \(1\). The numerator stays in the upper half plane and the denominator in the lower one. So the imaginary part of any continuous logarithm changes by almost \(2\pi\) along the piece. That contradicts the previous point.
4. **Two pieces** (`rays_separate`). Each sector is connected and misses \(\Gamma\). By steps 2 and 3 the two sectors lie in different components of \(\mathbb C\setminus\Gamma\). Take the component of the first one and the union of all the others.
5. **The cut** (`landing_cuts`, `cutFrom_of_rayPair`). \(\Gamma\) meets \(\mathcal M\) only in \(p\).
6. **Statement 2** is step 5 together with `MandelbrotTip.shrinking_connected_nhds_of_separated`.

To compile it: `(cd formalization/weighted && lake build MandelbrotRays)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `MandelbrotExterior`, and `MandelbrotTip` with `CutpointSeparation` and `MandelbrotConnected`. This packet comes after theirs. From Mathlib: strict differentiability of a local inverse and the principal logarithm. No Jordan curve theorem is used.

## Boundary

- It does not show that any particular ray lands, or that any two rays land together.
- It does not construct small copies of \(\mathcal M\) and does not show that they shrink.
- The hypothesis of statement 2 fails at every point of a disc contained in \(\mathcal M\). It is meant for infinitely renormalizable parameters and other boundary points.
- `H4_RIGIDITY` and MLC stay open.

## Attribution

Parameter rays and their use for cutting \(\mathcal M\) are due to Adrien Douady and John H. Hubbard; fibers defined by such cuts, and the principle that a trivial fiber gives local connectivity, are due to Dierk Schleicher. The winding argument for the separation was written for this archive. No other formalization was used.
