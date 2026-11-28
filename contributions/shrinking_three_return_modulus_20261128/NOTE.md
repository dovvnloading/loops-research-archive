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

## Literal physical degeneration alternative (CI pending)

For p ≥ 17 and any actual signed tip c, let r be the literal sixth critical return and W_R the component containing zero of the full inverse image of B(0,R) under f_c^(3p). The actual sixth return is a positive real fixed point; the full invariant critical interval is in W_R for R>r. At any real fixed point of any finite quadratic iterate, its squared modulus on the vertical line increases by at most C y² for |y|≤1, by induction using the different orders of real and imaginary errors. Thus for every B>0 and sufficiently small R-r>0, the vertical segment at x=r of half-height B(R-r) lies in W_R. Connected-component membership follows from the invariant real interval and the connected segment. The standard two-modulus is at least 2B if closure(W_R) lies inside B(0,R); its reciprocal extremal length is at most 1/(2B). Otherwise the radius fails compact containment. This is an obstruction to uniform positive modulus down to the critical radius, for the actual polynomial, not a model map. It does NOT by itself establish the existence of admissible radii arbitrarily close to r, or settle arbitrary noncircular shrinks. The code is an unvalidated candidate until the full existing CI passes.

## Removing the possible vacuity: sharp limiting circle barrier (CI pending)

For Q_k(z)=1-k z², the third iterate has eight real roots for 1.79≤k≤1.8. Writing u=√(1/k), v=√((1-u)/k), w=√((1+u)/k), all u,v,w lie in [0,1]; Q_k³ factors as -k^7 times four factors (z²-a) with a nonnegative. Hence on every circle of radius R the exact limiting return has minimum modulus at the real endpoint: each individual factor does. A direct real expansion gives slope at least 2 on [0.117,0.13]. This sharp angular inequality is being used to select genuine smaller physical collars as p increases and the whole-disk error tends to zero. It is not yet the actual existence theorem; the uniform strip-height and perturbation-transfer steps are still required.
