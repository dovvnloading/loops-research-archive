# Referee report — narrowed quadratic exterior arithmetic

Date: 2026-12-10. Referee: OpenAI ChatGPT GPT-6.2, a separate self-review of the prior contribution; human specialist review: none.

**Disposition:** accept the precise quadratic arithmetic and rational/complex formal nonrelation results subject to final-head CI. The analytic transfer is separately gated by its own build and axiom audit. The actual classical Böttcher construction and equilibrium-measure interpretation are explicitly written inputs/corollaries, not claimed Lean theorems. The general prime-power counting theorem is **excluded from the merge scope**.

## Mathematical audit

The reciprocal polynomials have constant coefficient one; division in integer formal series and the jet-step identity are exact. The digit-weighted congruence class is a subring, not an ideal of the entire polynomial ring, and no illegal division by two occurs. The simultaneous template invariants and base case were rechecked. Reversal uses m binary places and k-1, and the shifted carry bound forces one additional power of two in each nontrivial Newton convolution term. The i=0 coefficient is exactly J_k; J_0=0. The odd normalized linear coefficient cannot cancel. These establish the full all-index law rather than finite evidence or sparse peaks. The weighted Gauss peak argument uses a *least* maximizing index, so other convolution terms at the summed index are strictly smaller. Its radius-dependent peak is unbounded while all polynomial-coefficient budgets remain bounded. Complex relation descent uses a rational linear functional preserving the nonzero highest polynomial coefficient; it does not assume a finite-dimensional rational structure on all of C.

The complex normalization and Cauchy transform were checked with their signs and hypotheses. On the exterior near infinity, F=1-c Phi'(c)/Phi(c); expansion of the equilibrium Cauchy kernel yields a_k=-integral z^k dmu, for positive k only. The analytic Taylor bridge uses convergence of the genuine normalized polynomial jets on an open neighborhood of zero; it does not assume the desired limit coefficients. The standard external uniformization is a classical analytic input, and the written normalized-log convergence proof is supplied in NOTE.md. None of this consumes boundary continuity or local connectivity. The complex-coefficient proof rules out algebraic relations, not all D-finite equations; the valuation pattern alone does not establish complex geometric boundary regularity.

The prior full referee report, prime-power proof, ten-degree finite modular audit, 335 companion-trace and 352 cyclic-count checks, plus the new pinned-unit proof and 632-case independent modular test, are preserved on [the separate prime-power branch](https://github.com/dovvnloading/loops-research-archive/tree/research/adic-exterior-prime-power-formalization-20261210). The complete general prime-power proof is not yet kernel verified. It is not part of the narrowed result.

## Verified source revisions and CI

- [d59db0c](https://github.com/dovvnloading/loops-research-archive/commit/d59db0ca88ba3963ec09492ac77909d50b39e50b): [weighted CI](https://github.com/dovvnloading/loops-research-archive/actions/runs/48613706163), 9460 build jobs; axiom audit passed 392 modules and 10377 declarations.
- [7b60c06](https://github.com/dovvnloading/loops-research-archive/commit/7b60c06f42dcbec13b8515dfd04e4d3f85d1980d): [weighted PR CI](https://github.com/dovvnloading/loops-research-archive/actions/runs/48617759095), 9464 build jobs; axiom audit passed 394 modules and 10609 declarations. All five arithmetic/Gauss modules compiled; all distinct PR workflows passed (one duplicate intake run was cancelled and superseded).
- [160b19c](https://github.com/dovvnloading/loops-research-archive/commit/160b19c6e817daa216d6343c6000f87252d4339f): [weighted CI](https://github.com/dovvnloading/loops-research-archive/actions/runs/48629024885) succeeded, including QuadraticExteriorComplex.lean.
- The new analytic module's initial compiler failures were repaired. Only a successful full build and transitive axiom audit of the current narrowed revision may certify it. A passed prior build is not sufficient for a new source revision.

The proof-trust audit allows only the repository's standard foundational axioms. No theorem-status ledger was edited. The exact finite scripts provide supplementary validation, not all-index proof. Literature search identified related inverse-map denominator work, not a priority claim for the moment law.

## Merge gate

Review the actual PR head against current main and confirm every required workflow has succeeded, including contribution intake, research validation, model-to-geometry coverage, weighted Lean and the transitive axiom audit. Do not bypass a failure or merge on earlier checks. The scope split deliberately preserves the novel but not fully formalized general prime-power extension outside main. This is an AI self-referee report, not independent human peer review.
