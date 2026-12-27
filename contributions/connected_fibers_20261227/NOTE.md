---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it found the argument given here, wrote the Lean proof and this note
human_review: none
---

<a id="connected-fibers-20261227"></a>

# Fibers of the Mandelbrot set are connected, so the mixed series criterion needs no quotient map

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set. The *fiber* of \(c\in\mathcal M\) is the set of \(x\in\mathcal M\) that no finite set cuts from \(c\). The *class* of \(c\) is the set of parameters that no two periodic rays tell apart from \(c\), as in the packet on portrait rigidity. The fiber is contained in the class.

1. **Proved.** Every fiber of \(\mathcal M\) is connected. So if \(c\) is isolated in its fiber, the fiber is \(\{c\}\), and \(c\) has a decreasing basis of connected relative neighborhoods whose diameters tend to zero.
2. **Conditional.** Let \(P_1(c)=c\), \(P_{j+1}(c)=P_j(c)^2+c\), \(D_n(c,d)=\prod_{j=1}^n(P_j(c)+P_j(d))\) and \(Q_n(c,d)=\sum_{k=0}^nD_k(c,d)^{-1}\), the mixed products and sums of `QuadraticMixedSusceptibility`. Suppose that for some \(r>0\), on the parameters \(d\) of the class of \(c\) with \(|d-c|<r\), no \(D_n(c,d)\) vanishes and \(Q_n(c,d)\) converges uniformly, with limit not \(0\) at \(d=c\). Then \(c\) has a decreasing basis of connected relative neighborhoods whose diameters tend to zero.
3. **Conditional.** In statement 2, nonvanishing and uniform convergence follow from \(|D_n(c,d)|\ge C\kappa^n\) for those \(d\), with \(C>0\) and \(\kappa>1\).
4. **Proved, and it limits statements 2 and 3.** If \(|D_n(c,c)|\) stays below a fixed bound for infinitely many \(n\), the series \(Q_n(c,c)\) does not converge, and statement 2 says nothing about \(c\).
5. **Conditional.** Statement 2 stays true if uniform convergence and the nonzero limit are replaced by this: for each of those \(d\), the numbers \(|D_n(c,d)\,Q_n(c,d)|\) are unbounded in \(n\).

What is new for the archive: `quadratic_fiber_criterion_20261128` has the same conclusion from the same series. It assumes in addition a continuous map from \(\mathcal M\) onto a locally connected space with connected fibers, which the archive does not have, and convergence on a whole fiber of it. Both assumptions are removed here.

## Evidence

The theorems are `fiber_isPreconnected`, `shrinking_connected_nhds_of_mixed_susceptibility` and `shrinking_connected_nhds_of_mixed_growth` in [MandelbrotFibers.lean](../../formalization/weighted/MandelbrotFibers.lean).

1. **Pieces** (`finiteCut_iff`, `IsPiece.exists_connected`). Call an open set around \(c\) with finite boundary a piece. A point is outside the fiber exactly if it is outside the closure of some piece. The intersection of two pieces is a piece. Each piece contains one with connected closure: the closure has finitely many components, because each meets the finite boundary, so the component of \(c\) is open in it.
2. **Fibers are connected** (`finiteFiber_isPreconnected`). By step 1 a fiber is an intersection of compact connected sets, any two of which contain a third. Two disjoint open sets that cover the intersection cover one of these sets, so one of the two does not meet the fiber.
3. **Isolated means alone** (`fiber_eq_singleton_of_isolated`). A connected set has no isolated point unless it is one point. The connected neighborhoods come from the finite cuts, by the packet on portrait rigidity.
4. **The series isolates \(c\)**. That is `isolated_of_uniform_limit` of the archive. From
   \[(c-d)\,Q_n(c,d)=\frac{P_{n+1}(c)-P_{n+1}(d)}{D_n(c,d)},\]
   convergence gives \(D_n^{-1}\to0\), so the limit of \(Q_n(c,d)\) vanishes for \(d\ne c\). It does not vanish at \(c\) and is continuous there. The theorem is applied to the class of \(c\) near \(c\), which contains the fiber of \(c\) near \(c\).
5. **Along a sequence of times** (`eq_of_mixed_unbounded`). The same formula reads \((c-d)\,D_nQ_n=P_{n+1}(c)-P_{n+1}(d)\). The right side is bounded for \(c,d\in\mathcal M\), so \(D_nQ_n\) can be unbounded only if \(d=c\).

Why statements 4 and 5 matter: the row is about infinitely renormalizable parameters. The script [check_mixed_products.py](check_mixed_products.py) evaluates the case \(d=c\) in decimal arithmetic at the limit of period doubling, \(c\approx-1.4011551890920\). It is a numerical observation and not a proof.

| \(n\) | \(D_n(c,c)\) | \(Q_n(c,c)\) | \(D_nQ_n\) |
| --- | --- | --- | --- |
| 256 | -3.0553 | -0.2469 | 0.75 |
| 512 | -3.0553 | -0.2674 | 0.82 |
| 1024 | -3.0553 | -0.2826 | 0.86 |
| 255 | 1681.2681 | 0.0804 | 135.2 |
| 511 | -4208.0590 | 0.0599 | -252.2 |
| 1023 | 10532.3839 | 0.0447 | 470.5 |

At \(n=2^k\) the product stays near \(-3.055\), so, as far as the numbers show, the series diverges there and the criterion for the full series does not apply to this parameter. At \(n=2^k-1\) the numbers \(D_nQ_n\) grow, by a factor near \(1.87\) for each doubling, so the criterion of statement 5 is not ruled out.

To compile it: `(cd formalization/weighted && lake build MandelbrotFibers)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `PortraitRigidity`, whose packet comes before this one, and `QuadraticMixedSusceptibility`. From Mathlib: compactness and connectedness only.

## Boundary

- What statements 2, 3 and 5 assume about the products and sums is not verified here at any parameter. The table is numerical, and it is only about \(d=c\). The criterion needs all nearby \(d\) in the class.
- Statement 5 does not avoid the hard part of the row. For \(d\ne c\) in \(\mathcal M\) the numbers \(D_nQ_n\) are always bounded, so proving them unbounded on the class is the same as proving that the class has no other parameter near \(c\).
- It constructs no small copies of \(\mathcal M\) and does not show that they shrink. `H4_RIGIDITY` and MLC stay open.

## Attribution

Fibers and their connectedness are due to Dierk Schleicher, with cuts by ray pairs; here cuts by arbitrary finite sets are used and the proof is topological. The mixed series criterion is this archive's own, from `quadratic_fiber_criterion_20261128`. The proofs were written for this archive. No other formalization was used.
