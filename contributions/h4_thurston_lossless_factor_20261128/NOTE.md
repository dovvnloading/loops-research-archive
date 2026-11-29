---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

# Candidate: even-mark pullback factor requires the entire marking

## Claim

Candidate before formalization: the loophole explicitly left open by PR #288 (add extra retained information to make literal two-step descent work) cannot produce any noninjective local factor of ordinary twice-iterated Thurston pullback which still recovers the normalized even marks. More precisely, for period 2m >= 6, the normalized even coordinates at the first m+1 successive two-step pullback states determine the entire initial normalized postcritical configuration, even for arbitrary valid choices of the intermediate lifts. Hence a factor that predicts these successive even-coordinate states cannot identify any distinct full markings. No dimension estimate, spectral approximation, critical-orbit comparison across parameters, or metric criterion is intended.

## Evidence

Classical screen and exact proof to follow before Lean source. The candidate builds on the scale-recovery obstruction merged in PR #288, but aims to rule out *every* lossy augmentation, not merely the original projection.

## Dependencies

H4_RIGIDITY remains open; no open obligation is used as a theorem. PR #288 is merged.

## Boundary

Draft claim; not yet proved or validated. This concerns literal full-map pullback with finite cyclic marks, not quadratic-like restriction renormalization or the entire H4 statement.

## Attribution

Thurston, Douady–Hubbard, Koch and Buff–Epstein–Koch; prior PR #288. Closest sources will be identified and checked before writing Lean.
