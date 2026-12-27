---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="mandelbrot-exterior-20261227"></a>

# The exterior map of the Mandelbrot set

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set, `QuadraticTwinMLC.mandelbrot`, and \(G\) the archive's escape rate of the critical value, `QuadraticEscape.parameterEscape`. There is a holomorphic bijection

\[ \Phi:\mathbb C\setminus\mathcal M\to\{|w|>1\} \]

with \(\log|\Phi(c)|=G(c)\), with \(\Phi'(c)\ne0\) everywhere, and with \(\Phi(c)/c\to1\) as \(c\to\infty\). There are no hypotheses.

Why this row needs it: single points of \(\mathcal M\) that cut it are found with parameter rays, and a parameter ray is the image under \(\Phi^{-1}\) of a straight ray. Until now the archive used this map as a named classical input. See section 3 of the note on [exact arithmetic of the exterior logarithmic derivative](../adic_exterior_rigidity_20261210/NOTE.md).

## Evidence

The theorem is `mandelbrot_exterior_uniformization` in [MandelbrotExterior.lean](../../formalization/weighted/MandelbrotExterior.lean). It is built on [MandelbrotConnected.lean](../../formalization/weighted/MandelbrotConnected.lean). Notation: \(Q_n(c)=f_c^n(c)\) with \(f_c(z)=z^2+c\), so \(Q_{n+1}=Q_n^2+c\), and \(U=\mathbb C\setminus\mathcal M=\{G>0\}\).

1. **Growth** (`log_le_parameterEscape`, `exists_unbounded`). For \(|c|\ge3\), \(G(c)\ge\log(2|c|/3)\). By the maximum principle for the \(Q_n\), every \(c\) with \(G(c)>s\ge0\) lies in an unbounded connected subset of \(\{G>s\}\). So a continuous function on \(\{G>s\}\) with values in \(2\pi i\mathbb Z\) that tends to \(0\) at infinity vanishes (`eq_zero_of_log`).
2. **Logarithms** (`exists_level_log`, `exists_log`). \(\mathcal M\) is connected and contains all \(2^n\) zeros of \(Q_n\). By the factor-by-factor logarithm of `hasLog_multiset`, \(Q_n(c)/c^{2^n}\) has a continuous logarithm \(E_n\) on \(\{G>s\}\) with \(E_n\to0\) at infinity, for every \(s>0\). By step 1 these agree for different \(s\), so \(E_n\) is defined on \(U\), and it is holomorphic.
3. **Limit** (`log_step_level`, `exists_limit_log`). Let \(s>0\). For large \(n\), \(|c/Q_n(c)^2|\le1/2\) on all of \(\{G>s\}\), and by step 1
\[ E_{n+1}=2E_n+\operatorname{Log}\bigl(1+c/Q_n^2\bigr). \]
So \(E_n/2^n\) converges geometrically on \(\{G>s\}\), and its limit \(A\) is holomorphic on \(U\) and tends to \(0\) at infinity. Put \(\Phi(c)=c\,e^{A(c)}\). Since \(|c\,e^{E_n(c)/2^n}|^{2^n}=|Q_n(c)|\), the limit gives \(|\Phi|=e^{G}\).
4. **One-to-one** (`injective_near_infinity`, `collision_propagates`, `dslope_ne_zero`). Let \(q(x,y)=(\Phi(x)-\Phi(y))/(x-y)\) for \(x\ne y\) and \(q(x,x)=\Phi'(x)\). Zeros of \(q\) are collisions and critical points, and \(G(x)=G(y)\) at each of them.
   - Near infinity \(q\) has no zeros, because \(1/\Phi(1/u)\) has derivative \(1\) at \(u=0\).
   - If \(q(a,b)=0\), then there is a zero \((x,y)\) with \(G(y)>G(b)\): choose \(y\) near \(b\) with \(G(y)>G(b)\), which exists by the maximum principle. On a small circle about \(a\), \(|q(\cdot,y)|\) stays above a fixed bound, and \(q(a,y)\) is close to \(0\), so \(q(\cdot,y)\) has a zero inside, again by the maximum principle.
   - The zeros of \(q\) with \(G\ge t\) form a compact set for each \(t>0\). If it were not empty, \(G\) would have a maximum on it, which the previous point excludes.
5. **Onto** (`surjOn_outside`). \(\Phi(U)\) is open. It is closed in \(\{|w|>1\}\), because \(\{s\le G\le S\}\) is compact for \(s>0\). The outside of the disc is connected.

To compile it: `(cd formalization/weighted && lake build MandelbrotExterior)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `MandelbrotConnected` (this packet comes after it), `QuadraticEscape` and `QuadraticTwinMLC`. From Mathlib: the maximum modulus principle, the open mapping theorem, the identity theorem, locally uniform limits of holomorphic functions and removable singularities.

## Boundary

- It proves none of H1 to H4 and it does not prove MLC. MLC is equivalent to a continuous extension of \(\Phi^{-1}\) to the unit circle; nothing here says anything about the boundary.
- It does not show that any parameter ray lands, and it gives no cut points and no small copies of \(\mathcal M\).
- It does not identify the power series of `QuadraticExteriorGauss` with this map. That needs one more step.
- `H4_RIGIDITY` should stay open.

## Attribution

The conformal map of the complement of \(\mathcal M\) is due to Adrien Douady and John H. Hubbard. They construct it from the Böttcher coordinates and use it to prove that \(\mathcal M\) is connected; here connectedness comes first, and the map is a limit of roots of the \(Q_n\). No other formalization was used.
