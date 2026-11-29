---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

# Candidate: arbitrary-stride descent cannot discard marking information

## Claim

For integers r >= 2 and m > 2^(r-1), at a center of exact critical period r*m, retain only the marks numbered 0,r,2r,...,(m-1)r, normalize by the mark r, and consider ordinary r-fold Thurston pullback. Candidate: every deterministic local factor retaining this prescribed readout is locally injective on the entire original finite marking, independently of inverse-branch choices. The stronger finite statement should recover the initial marking from m+1 successive readouts in the normalized marked-cover relation. This attacks the non-halving stride loophole left by merged PR #292, not the already dead even route.

## Evidence

Candidate stated before formalization. The intended argument uses exact equality of polynomial compositions of normalized quadratic covers on the cyclically retained marking, then a rigidity of nested squares. No metric or parameter-critical-orbit estimates are intended. Classical comparison and proof to follow.

## Dependencies

H4_RIGIDITY remains open. No open obligation will be assumed as a theorem.

## Boundary

Draft candidate only. No closure of H4, or obstruction to quadratic-like restriction renormalization, is claimed.

## Attribution

Thurston, Douady–Hubbard, Koch, Ritt and Engstrom; previous reviewed PRs #288 and #292.
