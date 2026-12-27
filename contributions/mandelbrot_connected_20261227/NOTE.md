---
ledger: H4_RIGIDITY
result: REPLACE with one of closes | partial | counterexample | obstruction | correction | evidence
ai: REPLACE with the AI system and model that did the work, or none
human_review: REPLACE with what a person checked, or none
---

<a id="mandelbrot-connected-20261227"></a>

# REPLACE with a title that says what is shown

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem. Referee decision, PR #288: route dead (obligation remains open). For every quadratic center of f_c(z)=z^2+c of exact critical period 2m ≥ 6, let sigma be the ordinary local Thurston pullback in the full marked moduli chart normalized at the critical point, critical value and infinity, and let F(x)=(x_{2j}/x_2)_{0 ≤ j < m} forget the odd cycle marks and normalize the retained ones. There is no set-theoretic function H on the retained coordinates satisfying F ∘ sigma^2 = H ∘ F on an open neighborhood of the center marking. The literal period-halving rigidity route via this two-step descent without extra marking data is dead; no other route or ledger status is changed. Evidence: formalization/weighted/ThurstonEvenForgetting.lean (ThurstonEvenForgetting.actual_center_fixed, ThurstonEvenForgetting.rescaled_valid_eventually and ThurstonEvenForgetting.no_factor_on_open_marked_chart); contributions/h4_thurston_even_forgetting_20261128/NOTE.md. Referee decision, PR #292: route dead (obligation remains open). For every quadratic center of exact critical period 2m ≥ 6, let sigma be ordinary local Thurston pullback in the full marked moduli chart normalized at the critical point, critical value and infinity, and let F(x)=(x_{2j}/x_2)_{0 ≤ j < m}. For any open neighborhood U of the center marking on which the local branch is defined, any set S and any functions E:U→S, D:S→C^m, H:S→S satisfying D(E(x))=F(x) on U and E(sigma^2 x)=H(E(x)) whenever x,sigma^2 x are in U, there is an open neighborhood V contained in U of the center marking on which E is injective on the full finite marking. The period-halving rigidity route via a genuinely lossy deterministic augmentation preserving this normalized even-mark readout is dead, including retention of the normalization scale alone; no other route or ledger status is changed. Evidence: formalization/weighted/ThurstonLosslessFactor.lean (retained_word_recovers_full_marking and equal_factor_states_force_same_marking); contributions/h4_thurston_lossless_factor_20261128/NOTE.md. Referee: https://github.com/dovvnloading/loops-research-archive/pull/292#issuecomment-7248550509. Referee decision, PR #296: route dead (obligation remains open). For every integer stride r ≥ 3 and integer m > 2^(r-1), at every quadratic center of f_c(z)=z^2+c of exact critical period rm, let sigma be the ordinary local Thurston pullback on the full marked moduli chart normalized at the critical point, critical value and infinity, and let F_r(x)=(x_{rj}/x_r)_{0 ≤ j < m}. For any open neighborhood U of the center marking on which sigma^r is defined, any set S, and any functions E:U→S, D:S→C^m, H:S→S satisfying D(E(x))=F_r(x) on U and E(sigma^r x)=H(E(x)) whenever x,sigma^r x are in U, there exists an open neighborhood V contained in U of the center marking on which E is injective on the full finite marking. The higher-stride rigidity route via a genuinely locally lossy deterministic factor of ordinary r-fold pullback preserving this normalized cyclic stride readout is dead in that range. The stride-two case was already recorded in #292; no other route or ledger status is changed. Evidence: formalization/weighted/ThurstonStrideAlgebra.lean (ThurstonStride.blockPoly_scaled_rigidity); formalization/weighted/ThurstonStrideFactor.lean (ThurstonStride.stride_polynomial_identity, ThurstonStride.stride_recovers_coefficients, ThurstonStride.stride_word_recovers_marking, ThurstonStride.stride_factor_lossless and ThurstonStride.actual_center_cycle); contributions/h4_thurston_stride_rigidity_20261128/NOTE.md. The finite cover results and center normalization are Lean-checked; the local ordinary Thurston chart identification and neighborhood shrinking are written mathematics. Referee: https://github.com/dovvnloading/loops-research-archive/pull/296#issuecomment-7249439868.

## Claim

REPLACE with one precise sentence: what this contribution establishes, with every hypothesis.

## Evidence

REPLACE with the full argument, construction, or source comparison. Number the steps. For a
computation, give the exact command, what it checks, and why that implies the claim. For Lean,
name the file and the theorem names.

## Dependencies

REPLACE with every ledger ID and every outside theorem this uses (author, paper, theorem number).

## Boundary

REPLACE with what this does not establish, and which part of the ledger statement stays open.
If you believe the ledger row's status should change, say so here and why; do not edit ledger.json.

## Attribution

REPLACE with credit for imported mathematics and earlier work in this archive that this builds on.
