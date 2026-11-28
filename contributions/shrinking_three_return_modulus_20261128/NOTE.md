---
ledger: NOV26_OPEN_3P_MODULUS
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="shrinking-three-return-modulus-20261128"></a>

# Actual shrinking three-return collars: modulus degeneration

## Claim

Research draft. Investigate whether the actual central pullback collars can have arbitrarily small modulus when their outer radius approaches the postcritical endpoint. No theorem or validation is claimed at this stage.

## Evidence

The fixed-radius construction and two-sided extremal length estimates in ThreeReturnExtremalLength.lean are prior work, not the target.

## Dependencies

NOV26_TIP_THEOREM; contributions/uniform_three_return_collar_20261127/NOTE.md.

## Boundary

No closure of F04, no MLC claim, no new theorem yet. Local Lean is unavailable; exact-head CI is required.

## Attribution

Builds on the archive's actual three-return geometry and standard curve modulus.

## First proof checkpoint (CI pending)

The registered ThreeReturnShrinkingStrip module gives a lower bound 2h/(R-x) for the standard two-modulus of a disk collar whose compact inner plate contains the vertical segment from x-ih to x+ih. The corresponding joining extremal length is at most (R-x)/(2h). This is an intermediate estimate, not yet a result about the critical return family. The next step must link the segment to the literal physical pullback, not posit it.
