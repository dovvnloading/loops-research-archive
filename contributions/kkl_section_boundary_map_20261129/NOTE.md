---
ledger: KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="kkl-section-boundary-map-20261129"></a>

# Direct Appendix D source-demand certificate and section decomposition

## Claim

On the actual archived 396 source occurrences, the numbered-section partition
has a unique owner for every occurrence. Appendix D (Wanderers) has eight
occurrences, fewer than the 18 Value occurrences. This packet constructs
a direct finite typed demand table for those eight occurrences, and a
source-audited inventory of 19 additional prose invocation anchors. It also has 275 separately indexed symbol/expression-use sites, including implicit quantified operands, with a typed binding at each site. It
provides 165 binder records, 30 formal-to-actual call records, hypothesis
operand substitutions, an acyclic typed constructor-operand graph for every binder, and separate types for parameterized lifts and
all-trace geometric restrictions. The Lean certificate checks exact occurrence
identity, resolved node, per-call origin, total substitution and type matching and topologically ordered constructor dependencies.
The section assembly theorem supplies the Appendix D finite-table case without
assuming it, leaving eight strictly smaller section cases. The typed declaration/callee table identifies each call as a bibliographic, definition, construction, theorem, statement or analytic-demand use; references to native definitions are checked against the archived label identities.

This is a finite source-demand certificate, not a proof of the Wanderers
analytic estimate or of the full semantic source-map obligation. In particular,
the formulas and binder descriptions are source-audited strings with typed
operand slots, not fully elaborated geometric propositions in Lean.

## Evidence

Source: KKL, [arXiv:2606.27272v1, Appendix D](https://arxiv.org/html/2606.27272v1#A4),
and Kahn–Lyubich, [The quasi-additivity law in conformal geometry](https://annals.math.princeton.edu/wp-content/uploads/annals-v169-n2-p05.pdf)
(KL09), §§2.2–2.6 and Proposition 3.1. Coordinates and resolved nodes are
from the repository's locked `research/mlc_unified/kkl_wave_atomic_source_occurrence_manifest.json`.
The raw locked TeX is not tracked in the Git tree. The independent lexical transcript in `wanderers_locked_lexical_manifest.json` was transcribed from the published v1 rendering; `verify_locked_wanderers.py` checks it against the actual TeX, using the three files in the generator's `.tmp_wave_audit` directory if present, or fetching the official versioned arXiv source archive. It verifies each SHA-256 before parsing and regenerates the full existing manifest entry by entry. The new checker is automatically run by the existing contribution-intake workflow; absence of source, an unclassified event, an extra or missing event, a formula mismatch, or an incorrect join to the Lean table fails the check. No workflow modification is required.

The partition follows numbered headings, including recursive inputs:

| Section | Locked source span(s), inclusive | Occurrences | Disposition |
|---|---|---:|---|
| §2.7 Value | value1.tex 1–125 | 18 | open |
| §3 Parabolic optimism | main 688–749 | 24 | open |
| §4 Trichotomy | main 750–912 | 28 | open |
| §5 Aligned/tame | main 913–1141; not-all-good2.tex 1–606 | 131 | open |
| §6 Waves | main 1142–1797 | 152 | open |
| Appendix A Markings/WAD | main 1839–2181 | 23 | open |
| Appendix B Translation markings | main 2182–2235 | 6 | open |
| Appendix C Clones | main 2236–2341 | 6 | open |
| Appendix D Wanderers | main 2342–2410 | 8 | finite certificate |

The term "main" denotes waves-with-Misha.tex. Section ownership is used
only to split the domain, never as a demand selector. In particular six
citations to the same KL:QA boundary node receive distinct call records.

| D source line:column | Resolved use | Exact demand key(s) |
|---|---|---|
| 2344:84 | KL:QA comparison | qa_context |
| 2370:80 | KL:QA route definition | route_def_C, route_def_C1, route_def_C2 |
| 2390:110 | KL:QA good paths | good_trim |
| 2391:471 | KL:QA little rectangles | little_rectangles |
| 2393:196 | KL:QA buffers | kl09_four_buffers, four_buffers |
| 2393:465 | D.3 work backwards | work_backwards |
| 2406:43 | KL:QA Galois refinement | galois_refinement |
| 2406:396 | D.2 inequality | galois_case_reuse |

All eight identities, full source spans and resolved nodes, the 19 prose
anchors and their individual demand keys, and all actual/formal pairs
are in `wanderers_source_table.json`. The same finite table is embedded in
`KKLSectionBoundaryMap.lean`. Each call is checked against its own signature;
the same external definition can occur at distinct sites with different
actual substitutions. No D/W/T display row is assigned or used.

The internal D.3 use is checked against the declared D.3 signature, and the D.2 reuse is checked against the full D.1 signature after the carrier substitution X→Z and X-complement→Z-complement, not against a hand-picked shorter list of hypotheses. The critical distinctions in the table are: original source and target,
their compact-family complements, per-path base-cut surfaces and the
Galois refinement; original/trimmed/retained foliations; route classes
versus terminal segments and little rectangles; selected compact
families versus their preimages; and lift fiber products versus all
proper paths contained in the geometric trace. The constructor graph identifies every binder as declared, universally quantified, chosen, defined, or a notation-repair input and checks the mathematical sorts of every dependent operand. Every displayed
hypothesis has explicit formal operand indices and the corresponding
actual binder keys, checked in Lean.

The KL09 route imports require bordered surfaces with suitable
archipelago boundary regularity, not merely arbitrary compact
connected sets. The four-buffer argument uses KL09's separation
hypotheses, and the printed D.3 proof is omitted. The exact KL09 Lemma 2.14 signature uses harmonic rectangles of widths greater than M>8, with side rectangles of width M/2. Its conditional harmonic realization has its own constructor sorts and witness slots; the width-four KKL partial-foliation demand is a separate row, not an identification of M/2 with 4. Proposition 3.1 records the containment of branch values as an output, not a hypothesis. These are demands,
not assumptions of this finite theorem. The Galois step records
the printed undefined F-hat as its own typed notation-repair binder (candidate F),
not an established identification. The Galois proof's length-area and buffer-loss demands use the Galois budget at D. The exact D.2 reuse uses the Galois budget at Dz=deg(gz), then enlarges it to a monotone degree budget at D!; the final theorem budget is a separate function of D, not the same fixed constant silently evaluated at a different argument. Width scaling/degree division and this budget enlargement are explicit required steps. These
analytic repairs remain separate from checking a finite signature
substitution.

`partition_exact`, `wanderers_strict_subcase`, `wanderer_atomic_total`,
`wanderer_prose_total`, `wanderer_table_typed`,
`distinct_lift_and_restriction`, `exact_budget_substitutions`, and `wanderers_checked_section` are the
finite certificates. `assemble_atomic_map` and `assemble_checked_sections`
give the actual-manifest case split. The stronger `assemble_native_source_boundary_map` also preserves the independent prose inventories, typed constructor graph and callee anchors. The packet checker
`check_section_map.py` compares the archive with the existing Lean
manifest projection, checks the eight direct assignments, reconstructs
the generated Lean tables from JSON, and runs the obligation show command.
The additional lexical certificate partitions the active Appendix D event stream into 21 contiguous clauses, with digests of 603 word/math/reference events, exact expected formulae, and 232 scoped symbol-site/actual/type triples for the 83 printed math islands. The checker covers the complete stream (no unmatched tail), verifies the eight atom IDs and 19 prose origins in order, and reconstructs the `lockedWanderersTranscript` Lean list byte-for-byte. `locked_wanderers_transcript_typed` checks its links to the existing binder table by kernel reduction; `wanderers_source_section_with_transcript` combines this check and the section proof. The semantic interpretation of the finite grammar is authored, not inferred by natural-language understanding. Negative fixtures check rejection of omitted, added and changed words, references and formulae. The original 275 sites include implicit construction operands as well as printed expressions; the new stream distinguishes these from actual printed math islands. The Lean proof uses kernel reduction and elementary list reasoning.
Compilation and contribution checks are run in repository CI because no
working local checkout or Lean executable is available in this environment.


### Appendix C continuation

The new independently authored Appendix C package uses the actual six locked
reference occurrences at lines 2294, 2296, 2301, 2305 and 2312 and an ordered
lexical transcript of the versioned source (Appendix C, pp. 66–68, arXiv:2606.27272v1).
Its 115 binder records, 29 call records, 16 prose demand anchors, and 538
scoped symbol/implicit operand sites are checked against the same Package
interface as D. The explicit graph/vertex carriers, tagged gate copies,
row-source matrices and target-row/source-column pushforward matrices are
different sorts. A fixed graph is not a family of varying graphs. The source
line 2254 repeats the terminal vertex on both sides of the recurrence and
leaves lambda unindexed; this is recorded literally, not silently fixed.
The printed positive-power reduced matrix is a valid definition but the
finite-delay eigenvector/root identification is a refuted demand.
The two C.2 calls bind different local trial parameters and C.6 binds the
independent real implicit-function parameter. The abstract plus-equation
root is not the actual clone Perron root.

The correction references the existing proved ledger entries
`KKL_PRINTED_CLONE_EQUATION_NO_GO` (orientation audit §6.1) and
`KKL_CLONE_EIGEN` (corrected clone theorem §§3,5), whose status and
evidence locators the checker verifies. No new proof of those results is
claimed. The archived `research/independent_audits/clone_spectral_referee_note.md`
addendum refutes reduced primitivity even when every clone is primitive;
irreducibility and strict return entropy are separately typed. The
negative-weight return matrix, its transpose, and the two gate-normalized
vectors have their own binders and hypotheses, not the printed plus
operator's type/sign substitutions.

`cloning_atomic_total`, `cloning_table_typed`,
`cloning_distinct_operators`, `cloning_refutation_and_correction`,
`cloning_transcript_typed`, `cloning_checked_section` and
`cloning_source_section` are the finite certificates;
`assemble_with_cloning_and_wanderers` specializes the existing assembly to
the two concrete section inventories. The new fail-closed
`verify_locked_cloning.py` compares the full ordered Appendix C source
event stream and checks the Lean projection. The rendered transcript was reconciled with the SHA-locked TeX: the two displayed bounds contain their own nested conditions, and the near-zero condition is a prose numeral, not a separate variable. This leaves 120 printed math islands in 556 events. The source comparison and
kernel build must succeed before counting this new candidate as a
completed section. The source comparison and contribution intake passed on
c78d9a7 (run 46559722269), but its root kernel job was cancelled by the
runner (exit 143) before this module reported a result. The checker now
sorts keys for duplicate detection and traverses the symbol/binding lists
in lockstep; the printed-site prefix traversal checks each of the same
site, actual and type equalities, falling back to the original lookup
for reused sites. No coverage or typing condition has been dropped.

### Value continuation (locked-source transcript reconciled)

The next package is the actual active value1.tex slice, lines 1–125. It has
18 atomic rows, 16 authored prose anchors, 137 typed binders, 34 calls, and
744 scoped symbol/operand sites. The archived typed incidence and
Value theorem are cited rather than re-proved. The literal exponent defect,
wrong-way basic-value pullback notation, reversed extrema wording, and
unresolved general-arc square inequality are retained as distinct demands.
No map orientation or analytic repair is silently inferred. The ordered transcript was independently extracted by CI from the SHA-locked
TeX, then reconciled to the authored binder list: 102 printed math islands
and 525 word/math/reference events. The combined operator and eigenweight
displays retain all their operands; the separate Val symbol is bound. The
printed i_n pushforward in the length definition has a separate repair binder,
and the literal reversed extrema bounds are not identified with corrected
bounds. The fail-closed checker rejects any missing formula, atom, or digest.
The Value candidate now has its transcript theorem and is supplied explicitly
in the conditional assembly of three sections; completion still requires the
exact head's source verification and kernel checks to pass.

Appendix C and D passed the complete kernel and intake gates at 6c7d920.
The repaired uniqueness check uses a fuel-recursive numeric sort, with an
exact equality fallback and a proof of equivalence to list uniqueness.

## Dependencies

The target's four closed prerequisites are
`FINITE_BINDER_PROOF_USE_LEDGER_COMPILER`,
`KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST`,
`KKL_IDEAL_PULLBACK_NATIVE`, and
`PARAMETRIZED_PULLBACK_KKL_EXHAUSTION_NO_GO`.
The finite proof uses the archived manifest projection from
`KKLSourceOccurrenceCover.lean` (reviewed #287/#291).
No open analytic ledger obligation is used as a proved premise.

## Boundary

Do not promote the parent to proved. Before validation of the new C package, the finite-map decomposition has eight named open parts: `ValueSectionMap`, `OptimismSectionMap`, `DichotomySectionMap`, `TameSectionMap`, `WaveSectionMap`, `MarkingsSectionMap`, `TranslationSectionMap`, and `CloningSectionMap`. `wanderers_source_section` proves the ninth case outright, and `assemble_native_source_boundary_map` supplies the finite global source-boundary map from those eight parts. `every_section_strict` checks that each named section has fewer actual archived occurrences than the whole. Each remaining section must provide independently source-audited prose and symbol-use inventories and a checked package over its exact occurrences; an empty or self-generated inventory is not a semantic source audit. The checked finite table is a
strict nonempty subset of the actual source occurrences and is reusable
in the full source-map construction. The new fail-closed checker is intended to certify lexical source coverage and the links of each printed math island and prose clause to the finite table. Its source comparison must succeed in CI before asserting that the transcript matches the locked TeX. It does not prove semantic correctness of the authored finite grammar, infer unstated analytic arguments, elaborate geometric predicate strings into propositions, or establish cross-section binding compatibility. The source was unavailable to the local shell, so the full source comparison is not claimed to have run locally. In particular US-05 is
the separate localized Wanderers call in §5 at not-all-good2.tex:498,
not this Appendix D theorem or its internal Galois call, and remains
open. No proof of MLC or of the Wanderers estimate is claimed. No
ledger status or dependency edges are changed.

## Attribution

Builds on the locked source manifest, the earlier direct-decoration
source audit, [#287](https://github.com/dovvnloading/loops-research-archive/pull/287)
and its referee's two finite obstructions, and [#291](https://github.com/dovvnloading/loops-research-archive/pull/291)
which integrated those obstructions without closing the parent.
[#297](https://github.com/dovvnloading/loops-research-archive/pull/297)
was reported abandoned by the user; its draft was inspected but left
untouched. No obstruction is being presented again as a solution.


### Section 3.2: parabolic optimism

The 24 exact source occurrences in lines 688–749 have distinct typed call records (36 total, including 12 prose origins) and 73 scoped binders. The controlling amplification orientation, printed reversal, fixed-b HTND convention, exceptional-type enlargement, and three branch substitutions at N are separate demands. The trichotomy and tame theorem use only their archived imported statements; the wave-amplification entry remains open. The transcript is reconciled to 484 source events and 84 printed math islands. The explicit theorem assemble_with_optimism_value_cloning_wanderers supplies this fourth witness in the five-case residual assembly. Verification requires the locked-source checker and Lean kernel build on this head to pass.


### Section 4: occupancy trichotomy

The 28 exact source occurrences in lines 750–912 are covered by 57 typed call records, including 29 authored prose origins, 191 binders and 1202 operand sites. The transcript contains 206 printed math islands and 1041 ordered word/math/reference events. The literal source macro `\\per` is the full period throughout (not the independent crossing threshold `n`), so the earlier draft's supposed index ambiguity is corrected; the actual `J_k=\\partial^C K_j` index mismatch and `O(1)` versus `O(\\per)` remainder discrepancy remain separate demands. The actual limb sets, lifted vertices, ideal boundary intervals, hull edges, and geometric inverse-trace families are distinct. The full native occupancy theorem is imported only at its archived scope. The explicit theorem `assemble_with_dichotomy_optimism_value_cloning_wanderers` now supplies five section witnesses with four named complementary cases. Source and kernel verification on the exact head are required before claiming completion.


### Four-part locked-transcript decomposition

The five finite certificates already passed at `46a44ec`. The new theorem
`locked_native_boundary_map_decomposition` proves a biconditional for
`FullLockedNativeBoundaryMap`: the four named residual parts are
`LockedTameSectionMap` (§5, 131 occurrences), `LockedWaveSectionMap`
(§6, 152), `LockedMarkingsSectionMap` (Appendix A, 23), and
`LockedTranslationSectionMap` (Appendix B, 6). Each requires its own
independently supplied symbol/prose inventory, complete typed package and
a transcript-to-binding join. The five completed sections use the actual
existing packages AND their actual locked transcript certificates, rather
than merely existential packages without transcript checks. The converse
extracts each residual witness from the full checked finite map.
`locked_map_to_native_map` recovers the earlier assembly conclusion.
`locked_decomposition_counts` checks 84 completed and 312 residual
atomic occurrences; `all_lift_restriction_types_distinct` gives
constructor disjointness uniformly across carriers.

**Ledger clause audit.** The section predicate checks scoped symbol and
binder/constructor typing, source-occurrence identity and per-call origins,
independent prose inventories, and total formal and hypothesis-operand
substitutions in the finite table. The transcript joins printed math
islands and reference/prose inventories to these tables. The separate
lift and restriction constructors remain distinct. The prior lexical
manifest is an input and no D/W/T display buckets are used as selectors;
the two PR #287 obstructions remain unaffected. This is a decomposition
of the finite checked source-map obligation, not a proof that the authored
inventories exhaust all universal geometric demands or that their strings
have the correct mathematical meaning. The independent source comparison,
cross-section signature compatibility, and all unresolved semantic
substitutions must still be audited for the strong ledger wording.
In particular this is not a proof of the eight unresolved substitutions
US-01--US-08 or of the analytic propositions named in the demands.

The locked TeX is not in the Git tree and was not available to the local
shell; the local environment has no Lean executable. No new section
inventory is asserted on the basis of lexical references alone.
CI must verify this head before the decomposition can be counted as
kernel-checked. The parent remains open. No ledger/status record changes.
