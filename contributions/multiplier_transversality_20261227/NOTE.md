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

Let \(f_c(z)=z^2+c\).

1. Follow a cycle of exact period \(P\ge1\) as the parameter \(c\) moves, and let \(\lambda(c)\) be its multiplier. If \(|\lambda(c_0)|\le1\) and \(\lambda(c_0)\ne1\), then \(\lambda'(c_0)\ne0\).
2. For each \(c\), at most one cycle of \(f_c\) has a multiplier with \(|\lambda|\le1\), \(\lambda\ne0\) and \(\lambda\ne1\).

There is no other hypothesis. By part 1 the multiplier is a local holomorphic coordinate of the parameter plane at every such cycle, for every period.

How this serves the row: draft pull request 381 shows that certain chains of satellite copies shrink, if the multiplier is a coordinate over discs of one fixed size around the points of the unit circle away from 1, for all periods at once. Part 1 is the first step of that estimate: at the unit circle itself the multiplier is a local coordinate. It gives a disc for each cycle. It does not give one size for all periods. Part 2 will be used to weaken the estimate that pull request 381 assumes.

## Evidence

The theorems are `multiplier_transverse_closed` and `cycle_unique` in [MultiplierTransversality.lean](../../formalization/weighted/MultiplierTransversality.lean).

Let \(b_i\) be finitely many nonzero points that \(f_c\) permutes: one cycle for part 1, two for part 2. Write \(i'\) for the index with \(b_{i'}=b_i^2+c\).

1. **A function with poles at these points** (`diff`, `exists_marks`). Put \(Q(z)=\sum_i\bigl(\beta_i(z-b_i)^{-2}+a_i(z-b_i)^{-1}\bigr)\), where \(\beta\) is constant on each cycle and \(a_{i'}=a_i/(2b_i)-\beta_i/(2b_i^2)\). Given \(\beta\), this has exactly one solution \(a\), because the multipliers are not 1.
2. **Its coefficients know the derivative** (`sum_coef_eq`). For one cycle and \(\beta=1\), \(\sum a_i=\lambda'/\lambda\).
3. **Invariance** (`Marks.push`). If \(\sum a_i=0\), then \(Q(z)/(2z)^2+Q(-z)/(2z)^2=Q(z^2+c)\).
4. **How much mass is lost** (`Marks.integral_defect_le`). By step 3, \(|Q(z)|+|Q(-z)|-|2z|^2|Q(z^2+c)|\ge0\). Its integral over any compact set that avoids the poles is at most \(4\pi\sum_i|\beta_i|\log^+\bigl(2|b_i|v_i/v_{i'}\bigr)\), for any positive weights \(v_i\). The proof removes a disc of radius \(tv_i\) around each \(b_i\), changes variables, and lets \(t\to0\). If the multipliers have modulus at most 1, the weights can be chosen so that the bound is 0 (`weights`).
5. **End** (`Marks.beta_eq_zero`). Then the integrand in step 4 vanishes everywhere. So \(Q(-z)/Q(z)\) is a nonnegative real number at every \(z\) near \(b_i\). If \(\beta_i\ne0\), it is holomorphic there and vanishes at \(b_i\), so it vanishes near \(b_i\). Then \(Q=0\) near \(-b_i\), hence everywhere, which is false near \(b_i\). So all \(\beta_i\) are 0.
6. **Part 1.** With \(\beta=1\) on one cycle, step 5 shows \(\sum a_i\ne0\), so \(\lambda'\ne0\) by step 2. For \(\lambda=0\) the statement follows from `center_multiplier_derivative_ne_zero`, which was in the archive already.
7. **Part 2.** On two different cycles choose constants \(\beta\), not both 0, for which the two sums of the \(a_i\) cancel. This contradicts step 5.

To compile it: `(cd formalization/weighted && lake build MultiplierTransversality)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `FastSatelliteParameters` and `QuadraticCenterMultiplier`.

## Boundary

- **The size of the disc is not uniform in the period.** That is what draft pull request 381 still needs, and it is not proved here.
- Multiplier exactly 1 is excluded in both parts, and multiplier 0 in part 2.
- Nothing is proved here about the size of any small copy of the Mandelbrot set. `H4_RIGIDITY` and MLC stay open.

## Attribution

That the multiplier is a local coordinate here, and that there is at most one such cycle, is classical and goes back to Adrien Douady and John Hubbard. The method with the function \(Q\) goes back to Adam Epstein and Genadi Levin. It was learned from the text of the public repository `elliotglazer/mlc-audit`, which works through a preprint by Jaswal. The proof was written for this archive, and no other formalization was used.
