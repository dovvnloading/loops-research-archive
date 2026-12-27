---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="repelling-points-land-20261227"></a>

# Every repelling periodic point is the landing point of a periodic ray

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(c\) be a parameter of this archive's Mandelbrot set, \(f_c(z)=z^2+c\), \(P\ge1\), and let \(y\) be a point with \(f_c^P(y)=y\) and \(|(f_c^P)'(y)|>1\). Then there are \(k\ge1\) and a direction \(e\), \(|e|=1\), with \(e^{2^{Pk}}=e\) such that the external ray of \(f_c\) in the direction \(e\) lands at \(y\).

This is the converse of `PeriodicRayLanding`, where every periodic ray was shown to land at a repelling or parabolic point. All cuts of the Mandelbrot set in this archive come from rays that land together, so both directions are needed to know where cuts exist.

## Evidence

The theorem is `lands_of_repelling` in [RepellingLanding.lean](../../formalization/weighted/RepellingLanding.lean).

1. Let \(G\) be the escape rate. Replace \(f_c^P\) by an iterate \(F=f_c^n\) with multiplier at least 8 at \(y\). There is a disc \(B\) around \(y\) of radius \(R\) and an inverse branch \(g\) of \(F\) on \(B\) that maps \(B\) into the disc of radius \(R/4\).
2. Let \(U\) be a component of \(B\cap\{G>0\}\). For \(z\in U\) within \(R/4\) of \(y\), \(G(z)\) is at most four times the average of \(G\cdot1_U\) over the circle of radius \(R/2\). The proof compares \(G\) with a harmonic polynomial that lies just above \(G\cdot1_U\) on the circle, by the maximum principle for \(\varphi_c\,e^{-p}\), and then uses the Poisson formula (`escape_le_circleAverage`).
3. Take \(x\in B\) with \(G(x)>0\) and let \(U_m\) be the component that contains \(g^m(x)\). Suppose they are all different. Then their shares of the circle tend to zero, because they add up to at most one. Since \(g(U_m)\subset U_{m+1}\) and \(G\circ g=2^{-n}G\), step 2 gives \(\sup_{U_m}G\le\frac12\sup_{U_{m+1}}G\) from some \(m\) on. As \(G\) is bounded on \(B\), it would vanish on \(U_m\), which is false (`exists_returning_piece`).
4. So \(U_i=U_{i+k}\) for some \(i\) and \(k\ge1\). Join \(g^i(x)\) to \(g^{i+k}(x)\) by a path in \(U_i\), and lift it to the right half plane, where the external map is \(\exp\). The lift and its images under \(u\mapsto(u+2\pi im)/2^{nk}\) run to the fixed point \(i\tau\) of that map. So \(e^{i\tau}\) is periodic, its ray lands by `PeriodicRayLanding`, and it stays close to points that tend to \(y\).

To compile it: `(cd formalization/weighted && lake build RepellingLanding)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `JuliaExterior`, `PeriodicRayLanding`, `LimbEstimate` and `FastSatellites`, whose packets come before this one.

## Boundary

- The theorem says that some ray lands at \(y\). It does not say which one, how many, or with which rotation number.
- It is a statement about one Julia set. Nothing about the parameter plane is proved here: no edge of a hyperbolic component, no small copy, no bound on the size of a copy.
- Parabolic points are not covered.
- `H4_RIGIDITY` and MLC stay open.

## Attribution

The theorem is due to Adrien Douady. The proof here was written for this archive and no other formalization was used. Step 3 replaces the usual count of tracts by a comparison of harmonic functions with disjoint supports, in the manner of Carleman.
