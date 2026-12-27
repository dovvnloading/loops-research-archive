---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="multiplier-transversality-20261227"></a>

# The multiplier of a cycle never stalls on the closed unit disc

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(f_c(z)=z^2+c\), and follow a cycle of exact period \(P\ge1\) as the parameter \(c\) moves. Let \(\lambda(c)\) be its multiplier. If \(|\lambda(c_0)|\le1\) and \(\lambda(c_0)\ne1\), then \(\lambda'(c_0)\ne0\).

So the multiplier is a local holomorphic coordinate of the parameter plane at every such cycle, for every period. There is no other hypothesis.

How this serves the row: draft pull request 381 shows that certain chains of satellite copies shrink, if the multiplier is a coordinate over discs of one fixed size around the points of the unit circle away from 1, for all periods at once. This note proves the first part of that estimate: at the unit circle itself the multiplier is a local coordinate. It gives a disc for each cycle. It does not give one size for all periods.

## Evidence

The theorem is `multiplier_transverse_closed` in [MultiplierTransversality.lean](../../formalization/weighted/MultiplierTransversality.lean).

Let \(b_0,b_1,\dots\) be the cycle, with \(b_{i+1}=b_i^2+c\) and \(\lambda=\prod_{i<P}2b_i\ne0\).

1. **A function with poles on the cycle** (`diff`, `exists_data`). Put \(Q(z)=\sum_{i<P}\bigl((z-b_i)^{-2}+a_i(z-b_i)^{-1}\bigr)\), where \(a_{i+1}=a_i/(2b_i)-1/(2b_i^2)\). This has exactly one periodic solution, because \(\lambda\ne1\).
2. **Its coefficients know the derivative** (`Data.sum_eq`). \(\sum_{i<P}a_i=\lambda'/\lambda\).
3. **Invariance** (`Data.push`). If \(\sum a_i=0\), then \(Q(z)/(2z)^2+Q(-z)/(2z)^2=Q(z^2+c)\).
4. **How much mass is lost** (`Data.integral_defect_le`). By step 3, \(|Q(z)|+|Q(-z)|-|2z|^2|Q(z^2+c)|\ge0\). Its integral over any compact set that avoids the poles is at most \(4\pi\log^+|\lambda|\). The proof removes a disc of radius \(t\prod_{j<i}|2b_j|\) around each \(b_i\), changes variables, and lets \(t\to0\). Only the ring at the last point of the cycle leaves something, namely \(2\pi\log^+|\lambda|\), and every set is counted twice.
5. **End** (`Data.sum_ne_zero`). If \(|\lambda|\le1\) and \(\sum a_i=0\), the integrand in step 4 vanishes everywhere. So \(Q(-z)/Q(z)\) is a nonnegative real number at every \(z\) near \(b_0\). It is holomorphic there and vanishes at \(b_0\), so it vanishes near \(b_0\). Then \(Q=0\) near \(-b_0\), hence everywhere, which is false near \(b_0\).

For \(\lambda=0\) the theorem follows from `center_multiplier_derivative_ne_zero`, which was in the archive already.

To compile it: `(cd formalization/weighted && lake build MultiplierTransversality)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `FastSatelliteParameters` and `QuadraticCenterMultiplier`.

## Boundary

- **The size of the disc is not uniform in the period.** That is what draft pull request 381 still needs, and it is not proved here.
- Multiplier exactly 1 is excluded. At a cusp the derivative does not exist in this sense.
- Nothing is proved here about the size of any small copy of the Mandelbrot set. `H4_RIGIDITY` and MLC stay open.

## Attribution

That the multiplier is a local coordinate here is classical and goes back to Adrien Douady and John Hubbard. The method with the function \(Q\) goes back to Adam Epstein and Genadi Levin. It was learned from the text of the public repository `elliotglazer/mlc-audit`, which works through a preprint by Jaswal. The proof was written for this archive, and no other formalization was used.
