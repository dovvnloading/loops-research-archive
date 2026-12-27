---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="periodic-rays-land-20261227"></a>

# Periodic rays land

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, \(c\in\mathcal M\), \(f(z)=z^2+c\), and let \(G\) be the archive's escape rate `escape c`. Everything below is proved with no hypothesis.

1. **The exterior map.** There is a conformal bijection \(\varphi_c:\{G>0\}\to\{|w|>1\}\) with \(\varphi_c(f(z))=\varphi_c(z)^2\) and \(|\varphi_c|=e^{G}\). Its inverse \(\psi_c(w)\) is jointly continuous in \((c,w)\) for \(c\in\mathcal M\).
2. **Periodic rays land.** If \(|e|=1\) and \(e^{2^n}=e\) with \(n\ge1\), then \(\psi_c(re)\) converges as \(r\to1\), to a point \(y\) with \(f^n(y)=y\) that does not escape.
3. **Where they land.** Either \(|(f^n)'(y)|>1\) or \((f^n)'(y)=1\).

How this serves the row: in the packet on ray pairs, small connected neighborhoods follow from rays that land in pairs. This packet proves the landing part, for rays in the dynamical plane. It does not prove that two rays land together.

## Evidence

[JuliaExterior.lean](../../formalization/weighted/JuliaExterior.lean) has statement 1, [PeriodicRayLanding.lean](../../formalization/weighted/PeriodicRayLanding.lean) the other two. Write \(\Gamma(\zeta)=\psi_c(e^{\zeta}e)\) for \(\operatorname{Re}\zeta>0\). Then \(G(\Gamma(\zeta))=\operatorname{Re}\zeta\) and \(f^n(\Gamma(\zeta))=\Gamma(2^n\zeta)\).

1. **The map** (`exists_isExterior`, `IsExterior.bijOn`, `psi_tendsto`). \(\varphi_c\) is the limit of the \(2^n\)-th roots of \(f^n(z)\). The roots exist, because \(f^n\) has no zero where \(G>0\), and a loop there can be moved to infinity. Near infinity \(\varphi_c\) is close to the identity, which gives injectivity, surjectivity and continuity in \(c\) there. The relation \(\varphi_c\circ f=\varphi_c^2\) carries all three inward.
2. **Small steps** (`ray_osc`). Let \(\operatorname{Re}\zeta\) be small. Then \(\Gamma(\zeta)\) is close to a point \(y'\) with \(G(y')=0\), by compactness. On the disc of radius \(\operatorname{Re}\zeta/2\) around \(\zeta\) the function \(\Gamma-y'\) has no zero and is bounded by a constant \(B\). The Borel and Carathéodory inequality for its logarithm gives \(|\Gamma-y'|^2\le B\,|\Gamma(\zeta)-y'|\) on a fifth of the disc. So \(\Gamma\) moves little there.
3. **Landing** (`ray_lands`). By step 2, \(\Gamma(s/2^n)-\Gamma(s)\to0\) as \(s\to0\). Since \(f^n(\Gamma(s/2^n))=\Gamma(s)\), every accumulation point is fixed by \(f^n\). Fixed points are isolated. If there were two accumulation points, the ray would cross a small circle around one of them again and again, and there would be an accumulation point on the circle.
4. **Not attracting** (`one_le_multiplier`). Otherwise \(f^n\) would contract near \(y\), and going down the ray would move away from \(y\).
5. **No rotation** (`multiplier_eq_one`). Let \(\lambda=(f^n)'(y)\) with \(|\lambda|=1\ne\lambda\), and \(\ell=n\log2\). Put \(H(u)=\log(\Gamma(e^u)-y)\) on the half strip \(\operatorname{Re}u\le a\), \(0\le\operatorname{Im}u\le1\).
   - \(H(u+\ell)-H(u)\) tends to a number \(\beta\) with \(e^\beta=\lambda\), so \(\beta\) is imaginary and not zero.
   - Over \(N\) steps \(H\) therefore moves by at least \(N|\beta|/2\), while \(\operatorname{Re}H\) moves by at most \(C+\varepsilon N\).
   - \(e^H=\Gamma(e^u)-y\) is injective. Comparing the length of the image curves with the area of \(\{m\le|w|\le M\}\) in the metric \(|dw|/|w|\) gives (`length_area`)
     \[\frac{(N|\beta|/2)^2}{N\ell}\le2\pi\log\frac Mm\le4\pi(C+\varepsilon N).\]
   - For small \(\varepsilon\) this fails for large \(N\).

To compile it: `(cd formalization/weighted && lake build PeriodicRayLanding)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `QuadraticEscape`, `MandelbrotConnected`, `MandelbrotExterior` and two lemmas of `MandelbrotRays`; this packet comes after theirs. From Mathlib: the Borel and Carathéodory inequality, the change of variables formula, logarithms on simply connected sets, and isolated zeros.

## Boundary

- The rays are those of filled Julia sets, not the parameter rays of \(\mathcal M\).
- It does not show that every fixed point is a landing point, or that any two rays land together.
- It says nothing about rays that are not periodic, or about parameters outside \(\mathcal M\).
- It constructs no small copies of \(\mathcal M\) and does not show that they shrink. `H4_RIGIDITY` and MLC stay open.

## Attribution

The statements are classical and due to Adrien Douady, John H. Hubbard and Dennis Sullivan. The proofs were written for this archive. No other formalization was used.
