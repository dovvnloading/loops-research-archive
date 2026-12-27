---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="first-mandelbrot-cut-20261227"></a>

# The first cut of the Mandelbrot set, at -3/4

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, \(f_c(z)=z^2+c\), and for \(c\in\mathcal M\) let the ray in the direction \(e\) be \(s\mapsto\psi_c(e^{s}e)\), \(s>0\), as in the packet on periodic rays. Everything below is proved with no hypothesis.

1. **Landing persists.** Let \(e^{2^n}=e\). If for \(c_0\in\mathcal M\) the ray in the direction \(e\) lands at a repelling point \(y_0\), then for \(c\in\mathcal M\) close to \(c_0\) it lands close to \(y_0\).
2. **Patterns change only at special parameters.** Let \(e\) and \(e'\) be two directions of period \(n\). On a connected subset of \(\mathcal M\) that contains no parameter with a fixed point of \(f_c^n\) of multiplier \(1\), the two rays land together either for every parameter or for none.
3. **The first cut.** Take the two directions of period two, \(e^{\pm2\pi i/3}\). Whether their rays land together is locally constant on \(\mathcal M\setminus\{-3/4\}\). For real parameters in \(\mathcal M\) they land together if \(c<-3/4\) and apart if \(c>-3/4\). So \(\mathcal M\setminus\{-3/4\}\) is the disjoint union of two relatively open sets, one containing all real parameters of \(\mathcal M\) on the left of \(-3/4\) and the other all those on the right.

How this serves the row: the connected neighborhoods are to come from cuts of \(\mathcal M\). Statement 3 is the first cut this archive has proved without a hypothesis, and statement 2 is the mechanism for the others.

## Evidence

The theorems are `landing_stable`, `tangent_separates`, `third_locally_constant` and `cutFrom_three_quarters` in [FirstMandelbrotCut.lean](../../formalization/weighted/FirstMandelbrotCut.lean).

1. **Uniform expansion** (`expands`). If \(|(f_{c_0}^n)'(y_0)|>1\), there are \(q>1\) and \(r>0\) with \(|f_c^n(z)-f_c^n(w)|\ge q|z-w|\) for \(c\) within \(r\) of \(c_0\) and \(z,w\) within \(r\) of \(y_0\).
2. **Persistence** (`landing_stable`). For \(c_0\), a low piece \([x/2^n,x]\) of the ray lies close to \(y_0\). For nearby \(c\) it still does, since \(\psi_c\) is continuous in \(c\). The piece \([x/4^n,x/2^n]\) is mapped onto it by \(f_c^n\), so by step 1 it is at least as close. Going on, the whole ray below \(x\) stays close to \(y_0\), and so does its landing point.
3. **Local constancy** (`together_locally_constant`). If the two rays land at one repelling point for \(c_0\), then for nearby \(c\) they land at fixed points of \(f_c^n\) close to it, and by step 1 there is only one. If they land at two points, these stay apart.
4. **The special parameters for period two** (`tangent_two`). From \(f_c^2(y)-y=(y^2-y+c)(y^2+y+c+1)\), a fixed point of \(f_c^2\) of multiplier \(1\) exists only for \(c=-3/4\), and for \(c=1/4\) at \(y=1/2\).
5. **The parameter \(1/4\) does no harm** (`third_lands_re`). For real \(c\) the two rays are complex conjugates of each other, they are disjoint, and \(f_c\) exchanges them. So each stays in one half plane, and \(f_c\) moves its points to the other half plane. But \(\operatorname{Im}f_c(z)=2\operatorname{Re}z\operatorname{Im}z\) has the sign of \(\operatorname{Im}z\) when \(\operatorname{Re}z>0\). So a landing point has \(\operatorname{Re}y\le0\), and it is not \(1/2\).
6. **Left of \(-3/4\)** (`third_together`). All fixed points of \(f_c^2\) are real, by the factorization. The two landing points are complex conjugates, so they agree.
7. **Right of \(-3/4\)** (`third_not_together`). A common landing point would be real with \(y\le0\). The second factor has no real root. A root \(y\le0\) of the first has multiplier \(4y^2<1\), and rays do not land at attracting points.

To compile it: `(cd formalization/weighted && lake build FirstMandelbrotCut)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `PeriodicRayLanding` and `JuliaExterior`, whose packet comes before this one, and the definition `CutFrom` of `CutpointSeparation`. From Mathlib: strict differentiability of continuously differentiable maps.

## Boundary

- One cut does not give small neighborhoods. A parameter needs cuts that separate it from every other one.
- Statement 3 is about real parameters on the two sides. It does not say which side a given nonreal parameter is on.
- It does not use or prove that parameter rays land at \(-3/4\).
- It constructs no small copies of \(\mathcal M\) and does not show that they shrink. `H4_RIGIDITY` and MLC stay open.

## Attribution

The stability of landing at repelling points and the description of \(\mathcal M\) by ray pairs are classical and due to Adrien Douady and John H. Hubbard. The proofs were written for this archive. No other formalization was used.
