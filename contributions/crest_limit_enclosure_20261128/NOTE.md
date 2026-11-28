---
ledger: NOV26_OPEN_CREST_LIMIT
result: partial
ai: OpenAI ChatGPT GPT-6
human_review: none
---

<a id="crest-modulus-exponential-20261128"></a>

# Exponential pinching and first-order asymptotics for the actual four-return crest

## Claim

**Proposed theorem, awaiting CI validation.** For the actual selected quadratic
family `ActualTip (n+17) (c n)`, its complete physical circular parent
and all proper four-return descendants as defined in
`ActualCrestTransportLimit`, prove in Lean an explicit two-sided
rational enclosure of the **same** limiting ratio of all-curve moduli,
first obtain the nontrivial exponential pinching of its *literal*
original-plane all-density descendant modulus, for every period p≥100:

    (3/50)*4^(-p) < modulus(descendants).toReal - limitingIntegral
    modulus(descendants).toReal - limitingIntegral < 40000*4^(-p).

Here `limitingIntegral` is the same integral that the already-proved
physical modulus ratio converges to after parent normalization; both its
parameter `κ` and endpoint `r` are the uniquely selected ones. This
new two-sided exponential rate is the missing input to prove the predicted
`1/p` leading correction of the **physical ratio**. All claims are still
under CI compilation and may need elaboration corrections.

The new Lean module also proposes the exact physical ratio normalization\n\n    (3/50)*4^(-p)*(2π/log(2-2/p)) < R_p - (log2/log(2-2/p))*L\n    R_p - (log2/log(2-2/p))*L < 40000*4^(-p)*(2π/log(2-2/p)),\n\nwhere R_p uses the literal polynomial parent and descendant moduli, and L\nis the already-archived limiting coefficient. Its derivation cancels the\n**proved** physical parent modulus, not a proxy denominator. The complete\nsource compiles and is awaiting revalidation for this new theorem.\n\nThe archive already proves existence, qualitative convergence and
`1/3 < fullModelCoefficient κ r`, and this work does not count them
as discoveries. The previously reported decimal 0.347004986 remains uncertified; it is
not a theorem in this PR.
We will only claim a bound after it is compiled by Lean and is
connected to the physical modulus ratio via the existing theorem.

## Evidence

To be filled by committed Lean theorems and unchanged CI run.

## Dependencies

`GlobalCrestLimit`, `ActualCrestTransportLimit`,
`LimitingCrestLimit`, `LoopsLimitingCrestParameter`,
`CrestIntegralLimit`, exact source interval arithmetic and Mathlib.

## Boundary

F17's unrestricted KKL ideal-marking comparison and general Wave
transport remain open. The selected physical circular families are
not substituted for the unrestricted canonical Wave supremum. No
ledger status change, MLC, or H1-H4 is asserted.

## Attribution

Research by OpenAI ChatGPT GPT-6; human review none.
