---
ledger: KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP
result: obstruction
ai: OpenAI GPT-6.2
human_review: none
---

<a id="kkl-occurrence-cover-obstruction-20261128"></a>

# Two exact obstructions to coordinate- and label-indexed source ownership

## Claim

For the **actual archived** 396 atomic occurrences of the locked KKL Wave/Value/WAD/translation-marking/Wanderers source manifest, no total display-row assignment exists if an occurrence may choose a row by overlap with either its own source coordinates or its resolved definition coordinates, with a further fallback for genuine external-boundary occurrences. Even on the covered source occurrences, a row assignment factoring through resolved reference identity is impossible. These are no-go theorems for two specific finite compilation routes to the selected obligation, not a claim that a source-faithful semantic map cannot exist.

The exact obligation is: Complete the target-first source boundary map for the active KKL Wave, Value, WAD, translation-marking, and Wanderers program by binding every symbol and universal geometric restriction, assigning every atomic source occurrence and prose invocation to its exact typed demand, and filling the total theorem-hypothesis/formal-to-actual substitution table. Parameterized lifts remain separately typed from the entire geometric restriction. The generated lexical occurrence manifest and overlapping D/W/T display buckets are inputs, not a completed source package.

## Dependencies

- `KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST` (proved): the checked-in locked occurrence identities, coordinates and resolved reference nodes.
- `FINITE_BINDER_PROOF_USE_LEDGER_COMPILER` (proved): the finite source-package compilation context, not assumed to supply the missing semantic package.
- `KKL_IDEAL_PULLBACK_NATIVE` (imported) and `PARAMETRIZED_PULLBACK_KKL_EXHAUSTION_NO_GO` (proved): contextual prerequisites, not used as geometric hypotheses in these finite theorems.

The proof data are the repository's `research/mlc_unified/kkl_wave_atomic_source_occurrence_manifest.json` and the D/W/T table in `research/mlc_unified/direct_decoration_wave_proof_use_ledger.md`, at main 27715625159b143ad0c2d01f256199f14824d59b. The earlier note already warns that display buckets overlap and are not a completed binder table. The additional result here is an exact obstruction, including after a generous definition-coordinate fallback and on covered occurrences alone. No earlier closed or merged PR title naming this obligation was found in the 276 closed PRs examined, nor was it claimed in the open PRs when this draft was opened.

## Evidence

`KKLSourceOccurrenceCover.lean` contains the complete finite data, not a replacement model. The file index is 0 for waves-with-Misha.tex, 1 for not-all-good2.tex, 2 for value1.tex. A display row is a candidate if even one source line overlaps a listed interval in the same file. This is weaker than full containment. For endpoint-boundary choices, we also allow any row overlapping a resolved definition and a special boundary choice exactly for the manifest's genuine boundary statuses.

- `occurrence_census`, `source_cover_census`: 396 occurrences, 37 listed spans, 115 with no source-row candidate, 264 with exactly one, 17 with more than one.
- `endpoint_boundary_census`: even the enlarged candidate relation leaves 74 occurrences unassignable.
- `uncovered_witness`, `no_total_endpoint_boundary_selector`: the actual occurrence `occ:1AA08BB8826404BD32CC1B91` at main-source line 704 references the internal definition `def:7C330A1F7D7B86D6E9259756` at line 700 (life improvement). Neither site overlaps any listed display interval, and this is not an external boundary. Applying any alleged total assignment at this occurrence gives membership in the empty candidate list.
- `label_group_census`: among 137 resolved reference identities with at least one covered use, 30 have no common admissible source row across all their covered uses.
- `hammer_uses`, `no_label_factored_source_selector`: the actual hammer references `occ:BE4AC0A697C4B598DC54E1BC` at main-source line 947 and `occ:A0EE02D337528955CF64AED7` at not-all-good2 line 7 resolve to the same node `def:FEE80464C5FDA6EC7E6154E9`, yet their respective candidates are exactly T1 and T4. Any row assignment through node identity would have to take both distinct values. This proves the obstruction even after throwing away every uncovered occurrence.

The second theorem does not deny sharing a theorem declaration; it denies sharing its call-site owner by target identity alone under source-coordinate ownership. The first theorem is not a counterexample to the ledger's existential demand for an eventually completed semantic table: it excludes the specific route of merely assigning occurrences to the existing display spans or genuine boundary rows using source/definition coordinates. An adequate repair must introduce finer call-site keys and records beyond that coordinate candidate relation. These are distinct obstructions: fixing the uncovered cases alone cannot fix the second.

## Reproduction

Run `python contributions/kkl_occurrence_cover_obstruction_20261128/check_source_cover.py` at repository root. The checker parses the actual Markdown table and JSON manifest, reconstructs every Lean data record and every reference group, checks byte-for-byte correspondence of the embedded block, independently checks the census and witnesses, and executes the contribution tool's `show` command. The kernel proves the finite census and witness statements using reduction and derives the two universal nonexistence statements by contradiction. No new axioms or unproved geometric hypotheses are introduced.

The local chat environment had no GitHub clone access and no Lean executable. The obligation was therefore read directly from the pinned ledger and evidence via GitHub; the literal local `show` command and local intake check could not be executed before claiming. The checker will run `show` in repository CI. Build and intake status must be determined from CI, not from this note. Source/manifest correspondence is to the archived data; this contribution does not independently reconstruct the external locked TeX corpus.

## Boundary

The selected obligation remains open. No full typed binder map, prose invocation assignment, theorem-hypothesis substitutions, analytic realization, or comparison of geometric restrictions with parameterized lifts is proved. This packet only excludes the two stated routes and gives exact obstructions on the obligation's own source objects. No change to the ledger, no closure of any downstream obligation, and no claim of MLC.

## Attribution

This certificate uses the archive's previously proved atomic source manifest and its D/W/T catalogue as inputs; it does not claim authorship of those inputs or of KKL's mathematical results. The new finite obstruction and Lean proof attempt were produced by ChatGPT (GPT-6.2). No human review has been performed.
