---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="mandelbrot-connected-20261227"></a>

# The Mandelbrot set is connected

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

This archive's Mandelbrot set \(\mathcal M\), `QuadraticTwinMLC.mandelbrot`, is connected. There are no hypotheses.

Why this row needs it: every way from cuts of \(\mathcal M\) at single points to connected relative neighborhoods starts from a connected \(\mathcal M\). The three unmerged branches of 26 December on the last step of this row take it as the hypothesis `hconn` or do not reach neighborhoods at all, and nothing in the archive proved it.

## Evidence

The theorem is `mandelbrot_isConnected` in [MandelbrotConnected.lean](../../formalization/weighted/MandelbrotConnected.lean). Notation: \(f_c(z)=z^2+c\); \(G_c\) is the archive's escape rate, `QuadraticEscape.escape`; \(Q_n(c)=f_c^n(c)\), a monic polynomial in \(c\) of degree \(2^n\). A parameter lies in \(\mathcal M\) exactly when \(G_c(c)=0\), and \(G_c(c)=2G_c(0)\).

1. **Preimages stay connected** (`isPreconnected_preimage_quadratic`). If \(K\) is connected and \(c\in K\), then \(f_c^{-1}(K)\) is connected. Suppose two disjoint relatively open sets \(u\ni 0\) and \(v\) cover it, with \(v\) not empty. The sets \(u\cap(-u)\) and \(v\cup(-v)\) are symmetric and also cover it. Their images under the open map \(f_c\) cover \(K\), so they share a point of \(K\), and by symmetry the two sets share a point. That contradicts disjointness.
2. **Sublevel sets** (`isPreconnected_sublevel`, `exists_iterate_level`). So \(\{|f_c^N|\le R\}\) is connected as long as \(|f_c^N(0)|\le R\), with \(R\ge\max(2,|c|)\). Between any two levels \(a<b\) of \(G_c\) with \(a\ge G_c(0)\) there is such a set. It contains \(0\) and every zero of every iterate, because \(f_c^n(\zeta)=0\) gives \(G_c(\zeta)\le G_c(0)\) (`escape_of_orbit_eq_zero`).
3. **A logarithm in the dynamical plane** (`hasLog_factor`, `hasLog_multiset`, `exists_normalized_log`). Let \(s>G_c(0)\). The function \(z\mapsto(z-\zeta)/z\) has a continuous logarithm on \(\{G_c>s\}\) that vanishes at infinity: move \(\zeta\) to \(0\) inside the connected set of step 2, which stays at a positive distance. Multiplying over the zeros of \(f_c^n\), the function \(f_c^n(z)/z^{2^n}\) has one too, and it equals the principal logarithm for large \(|z|\).
4. **A logarithm in the parameter plane** (`exists_escape_path`, `exists_parameter_log`). For \(c\notin\mathcal M\) the critical value satisfies \(G_c(c)=2G_c(0)\), so the logarithm of step 3 can be evaluated at \(z=c\). By the maximum principle \(c\) is joined to the far region by a path on which \(G_c>s\). On such a path the logarithms for nearby parameters are compared, and they agree at the far end. So the value at \(z=c\) is continuous in \(c\), and \(Q_n(c)/c^{2^n}\) has a continuous logarithm on \(\mathbb C\setminus\mathcal M\) (for \(|c|<4\)).
5. **Counting zeros** (`card_eq_zero_of_log`, `orbit_ne_zero_of_split`). Suppose \(\mathcal M=A\sqcup B\) with both closed and \(0\in B\). Write \(Q_n=Z\cdot u\), where \(Z\) has the zeros in \(A\). Cut off the logarithm of step 4 outside a neighborhood of \(A\). This gives a function without zeros on the whole plane that equals \(1/Z\) far away. It has a continuous logarithm because the plane is simply connected. So \(Z\) has one on a large circle, and hence \(\deg Z=0\): no iterate \(Q_n\) vanishes in \(A\).
6. **End** (`isPreconnected_parameterEscape_zero`). Let \(V\) be a neighborhood of \(A\) that misses \(B\). For large \(n\), \(|Q_n|>5\) on \(\partial V\), and \(1/Q_n\) is holomorphic near \(\overline V\). By the maximum principle \(|Q_n|\ge5\) on \(A\). But \(|Q_n(a)|\le1+|a|\le4\) for \(a\in\mathcal M\). So \(A\) is empty.

To compile it: `(cd formalization/weighted && lake build MandelbrotConnected)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `QuadraticEscape` (the escape rate, its functional equation and its joint continuity) and `QuadraticTwinMLC` (the set, and \(|c|\le3\) on it). From Mathlib: the open mapping theorem, the maximum modulus principle, factorization of polynomials over \(\mathbb C\), and continuous logarithms on simply connected sets.

## Boundary

- This is one input to the last step of `H4_RIGIDITY`. It proves none of H1 to H4 and it does not prove MLC. A connected compact set need not be locally connected.
- It gives no parameter rays, no small copies and no cut points of \(\mathcal M\).
- `H4_RIGIDITY` should stay open. If the maintainer wants a separate ledger row for the connectedness of \(\mathcal M\), this file proves it.

## Attribution

That \(\mathcal M\) is connected is a theorem of Adrien Douady and John H. Hubbard. The usual proof constructs a conformal map of the complement; the proof here counts zeros instead. No other formalization was used.
