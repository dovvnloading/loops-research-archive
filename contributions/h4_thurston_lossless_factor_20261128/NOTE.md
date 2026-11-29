---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h4-thurston-lossless-factor-20261128"></a>

# Candidate: even-mark pullback factor requires the entire marking

## Claim

Candidate before formalization: the loophole explicitly left open by PR #288 (add extra retained information to make literal two-step descent work) cannot produce any noninjective local factor of ordinary twice-iterated Thurston pullback which still recovers the normalized even marks. More precisely, for period 2m >= 6, the normalized even coordinates at the first m+1 successive two-step pullback states determine the entire initial normalized postcritical configuration, even for arbitrary valid choices of the intermediate lifts. Hence a factor that predicts these successive even-coordinate states cannot identify any distinct full markings. No dimension estimate, spectral approximation, critical-orbit comparison across parameters, or metric criterion is intended.

## Evidence


### Classical screen before Lean source

- Sarah Koch, [Teichmüller theory and critically finite endomorphisms](https://people.math.harvard.edu/~kochs/endo.pdf), Adv. Math. 248 (2013), 573–617, introduction and Theorem 5.17, provides the inverse of Thurston pullback in the full marked moduli space and its algebraic extension. The native full chart is essential. This is the source of the normalized cover equations, not a result asserting that a prescribed smaller readout over a fixed finite number of inverse iterates recovers *all* of the full marking independently of branches.
- Buff–Epstein–Koch, [Eigenvalues of the Thurston operator](https://doi.org/10.1112/topo.12145), J. Topol. 13 (2020), 969–1002, studies finite unicritical spectra, including accumulation on the unit circle. No spectral-gap or differential-rank inference is used here.
- F. Takens, [Detecting strange attractors in turbulence](https://www.crcv.ucf.edu/gauss/info/Takens.pdf), Lecture Notes in Math. 898 (1981), 366–381, Theorem 1, proves delay-coordinate embedding for generic pairs of smooth diffeomorphisms and scalar observations on compact manifolds. The analogous generic embedding candidate is discarded. Our setting is an explicitly prescribed multivalued inverse-cover relation on the noncompact marked configuration chart, with a prescribed coordinate projection, exact all-branch recovery and a concrete horizon m+1. No genericity, continuity of the factor, metric estimates, or generic sampling theorem is used.
- PR #288 (merged at 37c0cfd2b71302f298d903a9cc4855e8c04a758b) proves recovery of the first even scalar from the two retained endpoint configurations. It does not recover the odd coordinates or rule out an arbitrary augmented readout. That is the new issue.

Retained candidate: equality of the normalized even marking for each of m+1 successive two-step states of two arbitrary valid marked-cover chains forces equality of every initial finite label. The resulting obstruction is to any noninjective deterministic refinement of the even readout that carries two-step pullback, not a proposal for a parameter-fiber sampling criterion. The new algebraic ingredient recovers the *intermediate* quadratic coefficient from the equal absolute even markings at both endpoints, removing all square-root sign ambiguity; the remaining labels then follow from the actual cover equations. Neither the general delay embedding theorem nor Koch's inverse-map theorem supplies this specific coefficient recovery as a direct specialization. No priority claim beyond this source comparison.


## Dependencies

H4_RIGIDITY remains open; no open obligation is used as a theorem. PR #288 is merged.

## Boundary

Draft claim; not yet proved or validated. This concerns literal full-map pullback with finite cyclic marks, not quadratic-like restriction renormalization or the entire H4 statement.

## Attribution

Thurston, Douady–Hubbard, Koch and Buff–Epstein–Koch; prior PR #288. Closest sources will be identified and checked before writing Lean.
