---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h4-thurston-even-forgetting-20261128"></a>

# Candidate: failure of two-step Thurston pullback descent under even-mark forgetting

## Claim

Candidate (before formalization): at any quadratic center of exact even period at least six, in the normalized postcritical configuration chart fixing 0, the critical value 1 and infinity, forgetting odd orbit marks and renormalizing by the first even mark does not give a local factor of twice-iterated Thurston pullback. In particular the direct restriction/forgetting route to H4 cannot work without extra state or a different operation.

## Evidence

The intended calculation is on deformations of marked configurations, not on two parameter critical orbits.

### Classical screen (before Lean source)

* Buff–Epstein–Koch, [Eigenvalues of the Thurston operator](https://doi.org/10.1112/topo.12145), J. Topol. 13 (2020), Theorems 1.4–1.5: the individual spectrum lies strictly inside the unit circle, but the union accumulates on it. A period-uniform spectral gap is already ruled out and is not our result.
* Koch, [Teichmüller theory and critically finite endomorphisms](https://people.math.harvard.edu/~kochs/endo.pdf), Adv. Math. 248 (2013), 573–617, introduction and Theorem 5.17: the inverse of pullback in moduli is algebraic for the relevant periodic critical points. This does not assert a factor through the moduli of a proper subset of marks for the twice-iterated local inverse.
* Buff–Epstein–Koch–Pilgrim, [On Thurston's pullback map](https://people.math.harvard.edu/~kochs/ThurstonMap.pdf) (2009), introduction: pullback on the full marked Teichmüller space and its various possible ranks. Filom, [On the Rank of the Thurston Pullback Map](https://doi.org/10.1093/imrn/rnac305), IMRN (2023), studies rank, not the following exact recovery of a forgotten scalar.

The strengthened candidate is finite and exact, for arbitrary distinct normalized configurations, not only at a center. In a pair of two-step lift chains, if both initial and final even-mark configurations agree after renormalizing by their first even marks, then the original first even marks agree before renormalizing. In particular a nonidentity common rescaling of the even marks (odd marks held fixed) cannot preserve the retained output for any choices of the two square-root lifts. This is stronger than failure of infinitesimal descent and not a consequence of a rank or spectrum bound. The forward-invariant smaller marking omits a critical value of the global quadratic second iterate, so the usual functorial forgetting theorem with all critical values retained does not apply. No priority claim beyond the sources examined.


## Dependencies

H4_RIGIDITY is open. No open ledger obligation will be assumed as a theorem.

## Boundary

Draft claim only; no H4 closure, no MLC proof, no validation claimed.

## Attribution

Thurston pullback and Koch's moduli-space description are the starting point. Buff–Epstein–Koch, Eigenvalues of the Thurston operator (2020), already rule out a global uniform spectral gap; that candidate is discarded.
