[![Five graduated rings trace four inverse doublings. Two of the sixteen final intervals lie inside the marked arc.](./figs/cover/four-doublings.webp)](./figs/cover/four-doublings.png)

*Four inverse doublings* · [Read the rings](./docs/COVER.md) · [Scene and exact arithmetic](./code/return_instrument.py)

# A Marked-Width Reduction of Mandelbrot Local Connectivity

**LOOPS** · Matthew Robert Wesney · [Manuscript](./marked_width_mlc_manuscript.pdf) · [Companion papers](./papers/README.md) · [Observatory](https://dovvnloading.github.io/loops-research-archive/) · [Citation](./CITATION.cff)

**The Mandelbrot local connectivity conjecture (MLC) remains open.** This project asks whether one can follow the same marked piece of a quadratic dynamical system across successive returns, measure the geometry of the paths that reach it, and use those measurements to recover the parameter. The [reduction](./research/mlc_unified/mlc_closure_proposition.md) is conditional.

| If you want to… | Start here |
| --- | --- |
| Work through the latest mathematics | [Which component does the return mark?](./research/independent_audits/marked_component_identification_20261216/NOTE.md) |
| Understand how the research fits together | [Research synthesis](./docs/RESEARCH_SYNTHESIS.md) · [Evidence map](./RESEARCH_MAP.md) |
| Review the recent pull requests | [Dated review with PR heads and referee links](./docs/research_review.json) · Research → Research map in the app |
| Verify a claim | [Ledger](./ledger.json) · [Formal and physical assumptions](./formalization/PHYSICAL_BRIDGES.md) · [Theorem index](./formalization/physical_bridge_index.json) |
| Contribute | [Open targets](./OPEN_TARGETS.md) · [Contribution guide](./CONTRIBUTING.md) · [Agent briefing](./AGENTS.md) |

## The first worked connection

In [#329](https://github.com/dovvnloading/loops-research-archive/pull/329) a period-four example asks how to recognize a small Julia set after projecting to a tree. [#345](https://github.com/dovvnloading/loops-research-archive/pull/345) asks whether a selected inverse can meet the physical Hubbard carrier without meeting a marked component. The [December 16 comparison](./research/independent_audits/marked_component_identification_20261216/NOTE.md) splits the questions and gives an argument for arbitrary primitive periods under stated hypotheses.

**1. Can the selected side meet the carrier?** Suppose the critical limb contains at most $b$ little Julia sets and $b<q$, where $q$ is the number of limbs. A marked point on the depth-$b$ side would place $b+1$ distinct consecutive phases in that limb. This rules out an anchor on that side. If the projection preserves the cut, connected model marks anchored on the other side and missing the root cannot cross it. Their hull also misses the side. Any carrier projecting into the hull therefore misses the selected predecessor. The proof works even without identifying the entire model. It suffices that no projection fiber straddle this cut, including the root endpoint.

**2. Which set is the mark?** Write $A_i=\pi(K_i)$ for the images of the physical little Julia sets. In the periodically repelling Kiwi dendrite, the argument puts every compact connected forward-cycling family $B_i$ containing the critical mark only in phase zero inside $A_i$. If the central return maps onto $B_0$, the remaining equality test is $s(B_0)=B_0$, where $s$ exchanges the two sheets. Isolation as a component of the inverse under the return suffices for this symmetry.

**3. What still needs proof?** The [source convention in KKL §2.5](https://arxiv.org/html/2606.27272v1#S2.SS5) matters. Check the terminal cut and projection bound for its specified carrier first. To identify the full lift, also verify the independent definition of the return mark and whether every fiber on the connecting arcs is taken. The [referee’s objection](https://github.com/dovvnloading/loops-research-archive/pull/345#issuecomment-7300543671) remains relevant. Neither PR has been merged into this argument as an accepted theorem.

The [selected-predecessor theorem](./research/mlc_unified/kkl_stationary_n2_selected_predecessor_endpoint.md), [component transport](./research/independent_audits/stationary_nonlc_predecessor_lift_20261126/NOTE.md) and [saturation of the physical phases](./research/independent_audits/stationary_fiber_saturation_20261126/NOTE.md) provide earlier inputs. The [Lean file](./MarkedComponent.lean) checks ten deductions given their hypotheses. The [finite verifier](./research/independent_audits/marked_component_identification_20261216/verify_marked.py) checks cyclic occupancy, doubling, and the two-sheet test. The topology, dynamics and source comparison are written arguments awaiting review.

## How the program fits together

A useful result tells the next researcher **what object survived the return**. Record the domain, the component, the inverse sheet, which side a path approaches from, and which constants survive a change of scale. The diagram is a reading guide. The ledger records exact dependencies.

```mermaid
flowchart TD
    Papers["Papers 1–3 · sheets, ends and protected paths"] --> Mark["H1 · realize the marked geometry"]
    Example["Exact examples and counterexamples"] -. test .-> Mark
    Mark --> Response["Response on marked surfaces"]
    Mark --> Wave["Wave families over long returns"]
    Response --> Measure["H2 · calibrate width"]
    Wave --> Measure
    Measure --> Compact["H3 · coercivity and compactness"]
    Compact --> Rigid["H4 · parameter rigidity"]
    Rigid --> Goal["Conditional reduction to MLC"]
```

| Research question | What has to pass to the next step |
| --- | --- |
| Which piece and access are selected? | [Marked domains](./research/mlc_unified/virtual_hull_realization.md) with consistent critical labels, sheet and approach side. |
| Which paths survive a return? | [Long-iterate Wave](./research/mlc_unified/virtual_long_iterate_wave.md) needs actual path families, continuation rules and interval action. |
| How do we compare their widths? | [Response realization](./research/mlc_unified/network_response_state.md) and [collar calibration](./research/mlc_unified/marked_collar_calibration.md) need compatible measurements on the same surfaces. |
| Can the estimates survive indefinitely? | [Transitions](./research/mlc_unified/neutral_transition_interface.md) must preserve the data and quantitative control needed for compactness and rigidity. |
| What else belongs here? | [Alternative criteria and selected families](./docs/RESEARCH_SYNTHESIS.md) can test specific implications or supply independent results. Their conclusions retain their own hypotheses. |

The response and Wave routes share **18 open prerequisites**. Their union covers **72 of the 95** open prerequisites of the MLC reduction. The [index generator](./scripts/research_index.py) computes the overlap from dependencies and hypotheses. These counts describe where results can be reused. They do not measure difficulty or completion.

## Status and recent work

The [ledger](./ledger.json) has **484** obligations. The manuscript source lock is **2026-07-27**. The ledger separately records 46 research updates. A merge, a passing computation or a formal implication alone cannot change the scope of a physical claim.

| Ledger status | Count | How to read it |
| --- | ---: | --- |
| Imported | **45** | Check the source and the hypotheses required here. |
| Proved | **323** | Read the statement with its assumptions. A conditional theorem can have open inputs. |
| Open | **116** | Includes problems outside the direct MLC reduction. |

The [16 December review](./docs/RESEARCH_SYNTHESIS.md) covers 34 PRs since #339, including six merges, five open reviews, nineteen drafts and four closed without merge. The app groups them by problem and links to the inspected revisions. The [earlier chronological README](https://github.com/dovvnloading/loops-research-archive/blob/32f361b3f563df9f02b55e439dfbb1ad254fc8a2/README.md) preserves detailed November results, source credits and reproduction commands.

<details>
<summary>Reviewed scope of earlier model-to-physical results</summary>

| Work | Scope carried forward from the ledger | Evidence |
| --- | --- | --- |
| [#87](https://github.com/dovvnloading/loops-research-archive/pull/87) Selected real tips p>=13 | **Written signed-chart argument** — For p>=13, local uniqueness, the degree-two return disks and c_p+2=(3 pi^2/2)4^-p+O(p16^-p) use uniform analytic estimates on the selected chart. The verifier checks their rational inputs. | [Note](./research/independent_audits/real_primitive_tip_family_all_p_20261116/NOTE.md) · [Verifier](./research/independent_audits/real_primitive_tip_family_all_p_20261116/verify.py) |
| [#91](https://github.com/dovvnloading/loops-research-archive/pull/91) All-period physical prime-end marking | **Conditional on v2 H1 and H2** — The 10/20 model distinguishes the covering and immersion tables. Identifying all physical accesses and the proper-path relation needs the nesting and ideal-marking proofs. | [Note](./research/independent_audits/real_primitive_tip_family_prime_end_identification_20261116/NOTE.md) · [Verifier](./research/independent_audits/real_primitive_tip_family_prime_end_identification_20261116/verify.py) |
| [#93](https://github.com/dovvnloading/loops-research-archive/pull/93) Typed all-period primitive-tip synthesis | **Finite incidence and conditional Wave interpretation** — The tabulated source and cover arc spans are 3/3/7 and 3/3/5. Their KKL interpretation requires v2 H1 and H2. The selected round equality also requires the marked conformal foliation. | [Note](./research/tip_family_theorem/THEOREM.md) · [Verifier](./research/tip_family_theorem/verify_chain.py) |
| [#92](https://github.com/dovvnloading/loops-research-archive/pull/92) Canonical KKL Wave sandwich | **Conditional on v2 H1–H3** — W_rad <= W_p,2* <= W_p* <= Q_p and 0.26 < liminf W_p* <= limsup W_p* < 0.78 require the physical marking, admissible witnesses and full-path upper comparison. | [Note](./research/independent_audits/real_primitive_tip_family_canonical_width_sandwich_20261116/NOTE.md) · [Verifier](./research/independent_audits/real_primitive_tip_family_canonical_width_sandwich_20261116/verify.py) |
| [#94](https://github.com/dovvnloading/loops-research-archive/pull/94) Pairable-wave serial loss | **Conditional leafwise serial inequality** — Loss or equality applies to a designated pair with a restriction from each child in every parent leaf and injectivity on their union (KKL Lemma A.11). | [Note](./research/independent_audits/tip_family_canonical_wave_gain_20261116/NOTE.md) · [Verifier](./research/independent_audits/tip_family_canonical_wave_gain_20261116/verify.py) |
| [#97](https://github.com/dovvnloading/loops-research-archive/pull/97) Strict limiting and p>=13 unbuffered Wave gain | **Archived scope:** **Conditional on v2 H1–H3** — The corrected rational comparisons give D_p>40/819 for p>=13 and 0.696<D_infinity<0.793 for the limiting model. The physical interpretation requires the full marked path comparison. **Current correction:** the original parameter-error radius was too narrow. The repaired dated verifier proves D_p>40/819 from one uniform box; the [separate split certificate](./research/independent_audits/tip_family_wave_gain_correction_20261123/NOTE.md) recovers D_p>11/126 using actual p=13 isolation and corrected boxes from p=14. | [Note](./research/independent_audits/tip_family_limiting_wave_gain_20261116/NOTE.md) · [Verifier](./research/independent_audits/tip_family_limiting_wave_gain_20261116/verify.py) |
| [#100](https://github.com/dovvnloading/loops-research-archive/pull/100) Strict independent unbuffered Wave gain for all p | **Archived scope:** **Conditional on v2 H1–H3** — For independently optimized unbuffered widths the four period bounds give D_p>1/100 for every p>=3 once the marked parent witnesses and all-child upper metrics are established. **Current correction:** its finite p=3..12 calculations are retained and its aggregate now invokes the repaired 40/819 tail. The [separate all-period runner](./research/independent_audits/tip_family_wave_gain_correction_20261123/verify_all_periods.py) uses the stronger split tail; both support the intrinsic November 23 physical width proof. | [Note](./research/independent_audits/tip_family_finite_p_wave_gain_20261116/NOTE.md) · [Verifier](./research/independent_audits/tip_family_finite_p_wave_gain_20261116/verify.py) |

</details>

## Two examples with different jobs

The **period-four angle portrait** in the app starts at $3/15$ and $4/15$. Doubling modulo one yields $(6,8)$, $(12,1)$ and $(9,2)$ in fifteenths before returning. The chords show angle pairings. The proof of the general component criterion uses no portrait-specific tuning.

The **period-27 testbed** checks [real restrictions](./research/independent_audits/real_quadratic_3_9_restrictive_certificate_20261105.md), [complex domains](./research/independent_audits/complex_two_scale_quadratic_like_certificate_20261105.md) and [symbolic markings](./results/period27_symbolic_marking.json) for nested period-three and period-nine returns. The center is attracting and has filled-set interior, so it fails **Paper 2's hypothesis H3** that $K(f)=J(f)$. Global H3 concerns analytic coercivity. The [tip](./results/period27_misiurewicz_tip.json) has a separate [ray portrait](./results/period27_tip_ray_portrait.json).

<details>
<summary>Inspect the two-scale figures and tip pairings</summary>

![Nested period-three and period-nine returns](./figs/readme/two-scale-return.svg)
![Complex return disks](./figs/readme/complex-return-disks.svg)
![Nine rational pairs at the tip](./figs/readme/tip-ray-portrait.svg)
![Transport of the two sets of internal angles](./figs/readme/two-scale-angle-map.svg)

</details>

## Read, run and verify

The [Observatory](./docs/OBSERVATORY.md) opens on the project. **Marked components** typesets the audit directly from its Markdown source. **Research map** connects PRs and notes to the prerequisites. **Evidence** and **Ledger & sources** lead to the archive. Explore, Atlas, Laboratory and Journal remain available for numerical work. A rendered image is evidence for a computation only within its stated precision.

Use Python 3.11 or newer, [the pinned Lean toolchain](./lean-toolchain) and Node.js with TypeScript stripping support. From the repository root, the focused mathematical checks are independent of the web build.

```sh
lean MarkedComponent.lean
python research/independent_audits/marked_component_identification_20261216/verify_marked.py
python code/verify_readme_integrity.py
python code/contribute.py targets --check
```

For the app, use `npm ci` then `npm run dev`. Run `npm run check` for the production build, tests and archive integrity. The npm scripts use `python3`. On Windows with only `python`, run `python scripts/prepare_data.py` then `npx vite`. See the [verification guide](./formalization/README.md), [renderer notes](./docs/ENGINE.md) and [deployment instructions](./docs/DEPLOYMENT.md).

## Authorship, sources and reuse

**Matthew Robert Wesney** directs the research, authors the synthesis and stewards the archive. The program builds on the original authors of the imported theorems, credited in the [manuscript](./marked_width_mlc_manuscript.pdf) and individual source notes. The archive records human and AI contributions, verification and review separately. The December comparison was prepared with OpenAI Codex and awaits independent mathematical review.

Use [CITATION.cff](./CITATION.cff) and include the exact revision when citing a later result. Original repository contributions are released under [CC0 1.0](./LICENSE). External sources retain their own terms.
