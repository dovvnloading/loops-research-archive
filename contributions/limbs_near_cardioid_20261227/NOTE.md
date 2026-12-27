---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="limbs-near-cardioid-20261227"></a>

# The limbs of the Mandelbrot set shrink

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, \(c\in\mathcal M\) and \(f(z)=z^2+c\). Everything below is proved with no hypothesis beyond the ones stated.

1. **Multiplier inequality.** If \(q\) different rays, all of period \(n\), land at one point \(y\), then \((f^n)'(y)=e^\beta\) for some \(\beta\) with
   \[q\,|\beta|^2\le 2\pi\,n\log2\;\operatorname{Re}\beta .\]
2. **Limbs of large period are close to the main cardioid.** If a ray of exact period \(q\) lands at a fixed point \(y\) of \(f\), then there is \(\omega\) with \(\omega^q=1\) such that
   \[|f'(y)-\omega|\le\frac{25}{q},\qquad \Bigl|c-\Bigl(\frac\omega2-\frac{\omega^2}4\Bigr)\Bigr|\le\frac{44}{q}.\]

3. **Limbs shrink.** Fix a direction of exact period \(q\). Let \(S\subset\mathcal M\) be connected, and suppose that for every \(c\in S\) the ray in that direction lands at a repelling fixed point of \(z^2+c\). Then \(S\) has diameter at most \(88/q\).

The point \(\omega/2-\omega^2/4\) lies on the boundary of the main cardioid, where the attracting fixed point has multiplier \(\omega\). In classical terms the sets in statement 3 are the connected parts of the limbs of \(\mathcal M\) attached to the main cardioid, without their roots.

How this serves the row: it is the first estimate in this archive that makes a family of pieces of \(\mathcal M\) shrink. It concerns limbs, not the small copies around an infinitely renormalizable parameter that the row is about.

## Evidence

The theorems are `multiplier_inequality`, `limb_near_cardioid` and `limb_diameter` in [LimbEstimate.lean](../../formalization/weighted/LimbEstimate.lean). Let the rays have directions \(e_1,\dots,e_q\), and write \(\Gamma_i(\zeta)=\psi_c(e^\zeta e_i)\) and \(\ell=n\log2\).

1. **Drift** (`ray_log`, `drift`). Let \(H_i(u)=\log(\Gamma_i(e^u)-y)\) on the half strip \(\operatorname{Re}u\le a\), \(0\le\operatorname{Im}u\le1\). Since \(f^n\) maps \(\Gamma_i(e^u)\) to \(\Gamma_i(e^{u+\ell})\), the difference \(H_i(u+\ell)-H_i(u)\) tends to a number \(\beta_i\) with \(e^{\beta_i}=(f^n)'(y)\). All \(\beta_i\) have the same real part \(b\ge0\).
2. **Lengths.** Over \(N\) periods \(H_i\) moves by at least \(N(|\beta_i|-\varepsilon)\) along every horizontal line. So the image of a rectangle of length \(N\ell\) under \(e^{H_i}\) has area at least \(N(|\beta_i|-\varepsilon)^2/\ell\) in the metric \(|dw|/|w|\) (`le_area_image`).
3. **Areas** (`ray_separated`, `length_area_sum`). Low enough, the \(q\) images are disjoint, and \(e^{H_i}\) is injective. They lie in an annulus \(\{m\le|w|\le M\}\) with \(\log(M/m)\le 2C+Nb+2N\varepsilon\). So
   \[\sum_{i=1}^q\frac{N(|\beta_i|-\varepsilon)^2}{\ell}\le2\pi\,(2C+Nb+2N\varepsilon).\]
   Letting \(N\to\infty\) and \(\varepsilon\to0\) gives \(\sum|\beta_i|^2\le2\pi\ell b\). So one of the \(\beta_i\) satisfies statement 1.
4. **The \(q\) rays** (`Lands.iterate`, `directions_injective`). If the ray in the direction \(e\) lands at a fixed point, so do those in the directions \(e^{2^i}\). For exact period \(q\) the first \(q\) of them are different.
5. **Statement 2.** Apply statement 1 with \(n=q\). Then \(f'(y)^q=e^\beta\) and \(q|\beta|^2\le2\pi q\log2\,|\beta|\), so \(|\beta|\le2\pi\log2<6\). Hence \(\omega=f'(y)e^{-\beta/q}\) is a \(q\)-th root of unity with \(|f'(y)-\omega|\le|e^{\beta/q}-1|\le12/q\) for \(q\ge6\). For smaller \(q\) the bound \(25/q\) holds trivially. Finally \(c=\lambda/2-\lambda^2/4\) for \(\lambda=f'(y)\).
6. **One drift for the cycle** (`HasDrift.square`, `HasDrift.unique`). The logarithms for the directions \(e\) and \(e^2\) differ, after a shift by \(\log2\), by a logarithm of \((f(z)-y)/(z-y)=z+y\), which converges along the ray. So \(\beta_i\) does not depend on \(i\), and \(\omega=f'(y)e^{-\beta/q}\) is determined by \(c\) and the direction.
7. **Continuity** (`drift_continuous`). Near a parameter where the landing point is repelling, the low part of the ray stays near the landing point, uniformly in \(c\) (`landing_uniform`). There \(f_c^n\) is close to one linear map, so the drift can be read off, up to a small error, at one fixed height. At that height the ray depends continuously on \(c\).
8. **Statement 3.** By steps 6 and 7, \(\omega\) is a continuous function on \(S\) with values in the \(q\)-th roots of unity, so it is constant. By statement 2 all points of \(S\) are within \(44/q\) of one point.

To compile it: `(cd formalization/weighted && lake build LimbEstimate)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `PeriodicRayLanding` and `FirstMandelbrotCut`, where this packet also splits `landing_uniform` off the proof of `landing_stable`, and `norm_le_two` of `CutpointSeparation`. From Mathlib: the change of variables formula.

## Boundary

- It does not show that every parameter of \(\mathcal M\) outside the main cardioid lies in a limb. That needs a periodic ray landing at a repelling fixed point, which is not proved here.
- It does not show that a given limb is connected. Statement 3 is about connected sets of parameters.
- So it does not yet give small connected neighborhoods at points of the main cardioid.
- The constants are not sharp.
- It constructs no small copies of \(\mathcal M\) and does not show that they shrink. Yoccoz's theorem on local connectivity is not proved. `H4_RIGIDITY` and MLC stay open.

## Attribution

Inequalities of this type are due to Christian Pommerenke, Genadi Levin and Jean-Christophe Yoccoz. The statement and proof here, with a constant that is not sharp, were written for this archive. No other formalization was used.
