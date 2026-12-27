---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="exterior-series-identified-20261227"></a>

# The exterior series belongs to the exterior map

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\Phi\) be the exterior map of this archive's Mandelbrot set \(\mathcal M\), and \(H(t)=t\,\Phi(1/t)\) with \(H(0)=1\). Then \(H\) is holomorphic near \(0\), and the Taylor series of

\[ F(t)=\frac{t\,H'(t)}{H(t)} \]

at \(0\) is the archive's rational series `QuadraticExteriorGauss.exterior`, whose \(k\)-th coefficient is an odd integer over \(2^{s_2(k)}\) for \(k\ge1\). Here \(s_2(k)\) is the binary digit sum. So \(F\) satisfies no nonzero polynomial relation with coefficients in \(\mathbb C[t]\). There are no hypotheses.

What this changes: section 3 of the note on [exact arithmetic of the exterior logarithmic derivative](../adic_exterior_rigidity_20261210/NOTE.md) says that the existence of the exterior map, its identification with the normalized roots and the convergence of the jets were classical or written inputs, not proved in Lean. All three are now proved in Lean, and the arithmetic of that packet is about the actual Mandelbrot set.

## Evidence

The theorems are `taylor_logDerivative` and `logDerivative_no_relation` in [MandelbrotExteriorSeries.lean](../../formalization/weighted/MandelbrotExteriorSeries.lean). The map comes from [MandelbrotExterior.lean](../../formalization/weighted/MandelbrotExterior.lean). Notation: \(Q_m(c)=f_c^m(c)\) with \(f_c(z)=z^2+c\), and \(R_m(t)=t^{2^m}Q_m(1/t)\) with \(R_m(0)=1\), the archive's `reverseFun`.

1. **The map is determined** (`exterior_map_unique`). Let \(\Phi\) and \(\Psi\) be holomorphic off \(\mathcal M\), with \(\log|\cdot|\) equal to the escape rate and with \(\Phi(c)/c\to1\), \(\Psi(c)/c\to1\) at infinity. Then \(\Phi/\Psi\) has modulus \(1\) everywhere, so it is locally constant. Every escaping parameter lies in an unbounded connected set of escaping parameters, so the constant is the limit \(1\).
2. **Logarithms near the origin** (`exists_jet_limit`). The exterior map is \(c\,e^{A(c)}\), where \(A\) is the limit of \(E_m/2^m\) and \(E_m\) is the logarithm of \(Q_m(c)/c^{2^m}\) that vanishes at infinity. Put \(\alpha_m(t)=E_m(1/t)\), \(\alpha(t)=A(1/t)\) and the value \(0\) at \(t=0\). These are holomorphic near \(0\), since the singularity is removable, and \(e^{\alpha_m}=R_m\), \(e^{\alpha}=H\).
3. **Convergence.** For \(|c|\ge3\) with escape rate above \(1\), \(|E_{N+m}(c)/2^{N+m}-A(c)|\le 2^{-m-1}\) for a fixed \(N\). So \(\alpha_m/2^m\to\alpha\) uniformly near \(0\), and the derivatives converge locally uniformly. Since \(tR_m'/R_m=t\alpha_m'\), the archive's normalized jets \(tR_m'/(2^mR_m)\) converge locally uniformly to \(t\alpha'=F\) (`normalizedJet_tendsto`).
4. **Transfer.** This is the hypothesis of `QuadraticExteriorAnalytic.Taylor_limit` and of `analytic_no_relation_of_limit`. Applying them gives the claim.

To compile it: `(cd formalization/weighted && lake build MandelbrotExteriorSeries)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `MandelbrotExterior` (this packet comes after it), `QuadraticExteriorAnalytic` and the modules of the packet of 10 December. From Mathlib: removable singularities, locally uniform limits of holomorphic functions, the maximum modulus principle and the identity theorem.

## Boundary

- It proves none of H1 to H4 and it does not prove MLC. The series lives at infinity and says nothing about the boundary of \(\mathcal M\).
- That \(F\) is not algebraic is not evidence for or against local connectivity.
- The remarks of the December note on harmonic measure are still written corollaries, not Lean theorems.
- `H4_RIGIDITY` should stay open.

## Attribution

The conformal map of the complement of \(\mathcal M\) is due to Adrien Douady and John H. Hubbard. The arithmetic of the series is this archive's packet of 10 December 2026. No other formalization was used.
