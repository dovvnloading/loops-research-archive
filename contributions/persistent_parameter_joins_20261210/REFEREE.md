# Referee report — PR 352

## Decision and scope

Revision requested before merge. The same AI assistant that developed the packet performed this adversarial technical self-review; this is not independent human or journal peer review. No ledger promotion, proof of MLC, or refutation of MLC is warranted. Merge only after the current head against the current main passes all applicable checks, including the weighted Lean build and transitive axiom audit. Do not substitute earlier green runs or Python arithmetic for current kernel verification.

## Claim-level audit

1. **Two-clock compact-component limit and local connectivity.** The intersection argument uses nested compact connected components containing the point. The local-connectivity direction uses compactness, a Lebesgue number for relatively open connected neighborhoods, and positive interior padding in each finite carrier. The ghost-component examples correctly illustrate why a single clock or prematurely fixed coarse components are insufficient. No computable convergence rate follows.
2. **Rational disk graphs.** Finite unions of closed connected disks have components corresponding to overlap-graph components. Distance comparisons use closed overlap and strict endpoint thresholds. A missing contact is a vacuous graph demand, not evidence of connectivity of arbitrary finite endpoints. In the limit directions true points have contacts, and sufficiently late endpoint disks attach using the strict padding and compactness. The disk unions need not be nested. The reference Python implementation is not a formally verified extraction.
3. **Defect spectrum.** The finite minimum exists if the set of bad pairs is nonempty; the strict distance threshold is needed for the equality case. The success and failure transfer statements use independent strict radius and tolerance margins. The failure statement concerns all sufficiently late carrier clocks and every subsequent endpoint clock, not merely a subsequence. The new cappedTolerance lemmas separate the actual real supremum and its positivity from the predicate formulation. Neither a real limsup computation nor a positive all-scale lower modulus is claimed.
4. **Period-two ceiling.** The algebraic same-height witnesses have separation asymptotic to at most (11/4+2e)t^2, while the first witness has distance at least (1-e/64)t from the cut. The parameter-plane separation and component membership are explicit RootCutData hypotheses. Milnor, Astérisque 261 (2000), Theorem 1.2, p.307, Lemma 6.1 and Theorem 6.5 supply the classical bridge at the actual -3/4 root; the ray-landing and component-uniformization results themselves are not independently formalized by this packet. The conclusion is an upper ceiling only, not global optimality of 11/4.
5. **Independent finite barrier.** The outward complex-orbit balls account for rounding and the entire input interval. At carrier 54 the certified vertical wall separates the two actual bounded endpoints at distance 7/128 within the radius 1/16 window. The proof does not require classical ray landing. The all-later graph obstruction has strictly positive clipping slack. This is a fixed-scale upper bound, not an all-scale obstruction to local connectivity.

## Reproduction and trust audit

- Executed the byte-identical finite barrier checker (blob 98e348cabec3cd7428f136230c6b3d6580ce57af): 2746 contiguous closed intervals, maximum subdivision depth 15, maximum escape step 53, positive minimum escape margin 47114000436527125/9223372036854775808; both trapping entry and return inequalities passed.
- Executed the byte-identical rational disk graph checker (blob ea734329e0b8a3dc59fc8615220996efbe0b1258), including its stage-zero count and synthetic witness.
- Added check_referee_graph.py (blob dae1fd77cf42f6d6fb5bdc085b4e28b49a2adda0), an independent all-pairs Fraction oracle using repeated set closure, rather than the implementation's lattice-offset BFS. All 508 deterministic cases agreed; 188 failure witnesses checked, 320 passes.
- The original three Lean modules passed the full weighted audit at d01795fff9997677caea28320c0681f95d279939 (run 48604829187). A later recoverable log showed successful compilation of DyadicOrbitBalls and BasilicaDefect before runner termination during the large finite barrier build. This is not a successful final-head audit.
- Split the wall certificate into 64 separately checked closed-band proofs and recombination, using proof-producing cbv and decide_cbv rather than native trusted computation; no weakening of the enclosure or topology.
- Formalized the capped real tolerance and its positivity equivalence and upper bounds. These new proofs also require compilation and audit.
- The local environment lacks the pinned Lean compiler; GitHub weighted CI remains the decisive kernel gate. No change to CI trust policy or the research ledger is authorized.

## Remaining acceptance conditions

Current-head build and transitive axiom audit; contribution intake and repository checks; no unresolved merge conflict; preservation of concurrent work on main. If any applicable check is not successful, leave this PR unmerged. External specialist peer review and an exhaustive originality search are not established by this report.
