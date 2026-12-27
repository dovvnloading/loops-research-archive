---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="copy-shape-route-20261227"></a>

# A shorter route to shrinking: compare each small copy with its own main component

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Let \(\mathcal M\) be this archive's Mandelbrot set and \(c\in\mathcal M\). Let \(C_0\supset C_1\supset\cdots\) be bounded sets of parameters that all contain the fiber of \(c\), and let \(H_n\subset C_n\setminus C_{n+1}\). Suppose there is a constant \(K\) such that for infinitely many \(n\) some disc of radius \(r_n\) lies in \(H_n\) and

\[\operatorname{diam}C_n\le K\,r_n. \tag{S}\]

**Then** the diameters of all \(C_n\) tend to zero, \(\bigcap_nC_n=\{c\}\), and \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.

The case to keep in mind: \(c\) is infinitely renormalizable, \(C_n\) are the small copies of \(\mathcal M\) around \(c\), and \(H_n\) is the main component of \(C_n\), the image of the main cardioid. A deeper copy never meets \(H_n\).

## What this changes in the plan

The plan of the archive controls towers of renormalizations of growing depth: rows `H1_MARKED_CONSTRUCTION`, `MBTT` with the `H2_*` rows below it, and `H3_COERCIVITY`. It then asks for rigidity in `H4_RIGIDITY`. By the claim above, a statement about single copies is enough. No compactness of towers and no rigidity of limits is needed for the parameters that it covers.

| Proposed step | Would replace | Status in this archive |
| --- | --- | --- |
| R1. The small copies around \(c\) exist, are nested, and contain the fiber of \(c\) | `H1_MARKED_CONSTRUCTION` | Not proved. `MandelbrotFibers` proves that the fiber is connected and that periodic rays do not separate its points. |
| R2. Bound (S), with one \(K\) for all copies in question | `MBTT`, the `H2_*` rows and `H3_COERCIVITY` | Not proved. This is the heart of the conjecture. |
| R3. Disjoint discs force the diameters to zero | the shrinking part of `H4_RIGIDITY` | Proved, `DisjointDiscShrinking`. |
| R4. A fiber that is a point gives small connected neighborhoods | the rest of `H4_RIGIDITY` | Proved, `MandelbrotFibers`. |
| R5. Parameters that are not infinitely renormalizable | row `YOCCOZ` | Cited, not proved. |

R2 is known to split by the kind of the copies. A copy is a satellite if it is attached to another component, and primitive if it has a cusp.

- **Infinitely many primitive levels.** (S) is to be proved for every primitive copy.
- **Satellite levels with unbounded ratios of periods.** (S) is to be proved at the levels where the ratio is larger than all ratios before it.
- **Satellite levels with bounded ratios.** (S) is not the right tool. Here one bounds the geometry at all levels and proves rigidity, which is closest to what `H3_COERCIVITY` and `H4_RIGIDITY` ask for. These rows are still needed for this case, with towers of bounded type only.

This table is a proposal. The ledger is not edited here.

## Evidence

The theorems are `tendsto_diam` and `shrinking_connected_nhds_of_boundedShape` in [CopyShapeRoute.lean](../../formalization/weighted/CopyShapeRoute.lean).

1. The sets \(C_n\setminus C_{n+1}\) are pairwise disjoint, so the discs are.
2. Disjoint discs in a bounded set have radii that tend to zero, because their areas have a finite sum. With (S) infinitely many \(C_n\) are small, and as they are nested all later ones are. This is `tendsto_diam_of_room` of `DisjointDiscShrinking`, which this packet brings in unchanged from the branch `research/swarm-area-shrink-20261226`, with its own note.
3. So \(\bigcap_nC_n\) has at most one point. It contains the fiber of \(c\), which is therefore \(\{c\}\). The neighborhoods come from `shrinking_connected_nhds_of_fiber`.

To compile it: `(cd formalization/weighted && lake build CopyShapeRoute)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row. From this archive: `MandelbrotFibers`, whose packet comes before this one, and `DisjointDiscShrinking`.

## Boundary

- No small copy of \(\mathcal M\) is constructed, and (S) is not proved for any copy.
- R1, R2 and R5 are open here, and so is the case of bounded ratios. Each is a long proof.
- `H4_RIGIDITY` and MLC stay open.

## Attribution

The comparison of a copy with its own main component, and the division of R2 into these cases, are the method of Manvir Jaswal's 2026 preprints and Kaarel Kurik's Lean proof. The area argument was found in this archive before, in the branch named above. The statements and proofs here were written for this archive, and no other formalization was used.
