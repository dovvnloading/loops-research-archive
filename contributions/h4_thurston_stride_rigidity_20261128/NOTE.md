---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h4-thurston-stride-rigidity-20261128"></a>

# Candidate: arbitrary-stride descent cannot discard marking information

## Claim

For integers r >= 2 and m > 2^(r-1), at a center of exact critical period r*m, retain only the marks numbered 0,r,2r,...,(m-1)r, normalize by the mark r, and consider ordinary r-fold Thurston pullback. Candidate: every deterministic local factor retaining this prescribed readout is locally injective on the entire original finite marking, independently of inverse-branch choices. The stronger finite statement should recover the initial marking from m+1 successive readouts in the normalized marked-cover relation. This attacks the non-halving stride loophole left by merged PR #292, not the already dead even route.

## Evidence

Candidate stated before formalization. The intended argument uses exact equality of polynomial compositions of normalized quadratic covers on the cyclically retained marking, then a rigidity of nested squares. No metric or parameter-critical-orbit estimates are intended. 
### Classical screen before any Lean source

* Sarah Koch, [Teichmüller theory and critically finite endomorphisms](https://people.math.harvard.edu/~kochs/endo.pdf), Adv. Math. 248 (2013), 573–617, introduction and Theorem 5.17, gives the full marked moduli-space inverse to ordinary Thurston pullback and its algebraic extension. This is the source of the normalized cover equations. The result does not identify a factor preserving a proper cyclic submarking.
* Buff–Epstein–Koch–Pilgrim, [On Thurston's pullback map](https://arxiv.org/abs/1104.2981), §2 and Proposition 5.1, gives functorial pullbacks with specified marked sets and a sufficient factorization/rank bound for certain decompositions retaining critical values. The global r-th iterate has all first r critical values, not just the r-th one. A direct appeal to functorial forgetting is unavailable, but that fact alone is not a proof of the arbitrary-factor no-go.
* Ritt (1922), Engstrom (1941) and the equal-degree polynomial decomposition theorem concern equality of compositions up to affine changes between layers. See [Giesbrecht, Some Results on the Functional Decomposition of Polynomials](https://cs.uwaterloo.ca/~mwg/files/mscthesis.pdf), §1.6, and the classical theorem overview in [Bavula (2010)](https://doi.org/10.1016/j.jalgebra.2010.06.003). A candidate consisting solely of uniqueness of a normalized quadratic decomposition is discarded as classical. The retained theorem is a dynamical no-go for arbitrary deterministic factors: the cyclically retained chart at *two* endpoints yields a polynomial identity despite independently forgotten input and output scales; the normalized decomposition peels all but the final input rescaling; consecutive blocks recover the missing scales and then all finite labels. Ritt's theorem neither asserts that the prescribed submarking determines such a polynomial identity nor gives the factor obstruction.
* Buff–Epstein–Koch, [Eigenvalues of the Thurston operator](https://public.websites.umich.edu/~kochsc/eigenvalues.pdf), is not an input; the already-classical uniform spectral-gap obstruction is not claimed.
* Merged PR #292 proves the route dead for stride 2 with m >= 3. It does not address stride r >= 3. The intended statement below includes all these higher strides with m > 2^(r-1), a concrete sufficient condition, not an assertion of sharpness.

New candidate retained: for every r >= 2 and m > 2^(r-1), equality of the prescribed normalized r-stride marking at m+1 consecutive r-step states of any two actual finite marked-cover histories forces equality on the full initial cyclic marking. Consequently every deterministic local factor retaining that readout at a center of exact critical period r*m is injective on a smaller neighborhood. No continuity of the encoder or inverse-branch selection is assumed. The threshold is the exact elementary degree bound for the nested cover polynomial in the square of its last variable; it is not an abstract sampling assumption. This specific arbitrary-stride no-go and finite all-branch implication are not results asserted by the classical sources above. No exhaustive priority claim.


## Dependencies

H4_RIGIDITY remains open. No open obligation will be assumed as a theorem.

## Boundary

Draft candidate only. No closure of H4, or obstruction to quadratic-like restriction renormalization, is claimed.

## Attribution

Thurston, Douady–Hubbard, Koch, Ritt and Engstrom; previous reviewed PRs #288 and #292.
