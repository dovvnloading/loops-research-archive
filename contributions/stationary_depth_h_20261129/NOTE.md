---
ledger: KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_DEPTH_H
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-depth-h-20261129"></a>

# Terminal-depth physical-root compatibility

## Claim

This packet concerns **only** the currently open DEPTH_H ledger row,
not the parent conditional reduction and not the strict-prefix complement.
In its original native stationary setting put \(H=b+2\). For every
independently supplied proper depth-\(H\) restriction with the declared
central small-Julia parent itinerary, write \(J_k\) for its actual
mixed-projection endpoint footprint as in merged #316.
We prove the whole component/address conclusion in the class
\[
 a\notin J_H,\qquad
 J_k\cap D\ne\varnothing\ (0\le k\le H),\qquad
 (T\cap D\text{ connected})\ \lor\ (J_H\cap Q_0\ne\varnothing).
\]
The complementary class at depth \(H\) is the **only** remaining part of this row.

## Evidence

### Inclusive specialization, not a new general induction

Use the exact source objects and proper-cover filled-graph substitution
in [#316's merged packet](../stationary_proof_used_parent_induction_20261129/NOTE.md):
the same proper restriction, mixed maps \(M_0=I_H,\ M_H=P_H\), connected
endpoint tail sets, actual filled set \(K^H\), and the actual graph
homeomorphism \(I_H|_{K^H}\). The source justification of the compact
terminal-tail closure and inner-end footprint in \(T\) applies at
every finite depth, including \(H\). The two proved canonical predecessor
chains explicitly supply their components, marks and parent maps through
\(H\), including the last arrow from \(H\) to \(H-1\).

As the [referee of #321](https://github.com/dovvnloading/loops-research-archive/pull/321#issuecomment-7253121785)
correctly observes, the actual theorem
physical_root_case_selection in StationaryProperParentSelection.lean
was proved for unrestricted finite depth, even though the ledger credited
only \(1\le n<H\). There is no strict-horizon premise in its Lean type.
We instantiate that theorem at the literal \(n=b+2\) in
depth_H_physical_root_selection, with the same original carrier \(T\),
the same \(Q_j\) and the same \(L_j=L_0^j\). It gives
ProperParentSelection at \(H\), including the entire footprint
containment \(J_0\subset L_H\) and the component equalities
\[
 L_j=\operatorname{Comp}_x((F^j)^{-1}(L_0)),
 \qquad x\in J_{H-j},\quad 1\le j\le H.
\]
The existing actual_parent_word theorem specialized at \(H\), now
depth_H_actual_word, extracts the ordered whole-set tuple \(w_H\)
from one common endpoint limit. No additional chosen anchor, collar,
model identification or existence of a particular Wave leaf is used.

### Genuine partition at the terminal clock

Let A_H be the universal compatibility assertion restricted to the
physical-root class above, and let B_H (Lean DepthHComplement) be the
same assertion restricted to its negation, at exactly \(H\).
Equivalently B_H is the class where \(a\in J_H\), or some \(J_k\)
misses \(D\), or \(T\cap D\) is disconnected and \(J_H\) misses \(Q_0\).
These two classes are disjoint and cover all actual restrictions
quantified by DEPTH_H, whether or not their ideal labels have been
physically identified. The Lean theorem depth_H_from_complement invokes
the proved A_H internally and assumes only B_H. The theorem is not an
equivalent single residual on the whole domain.

### Nonempty actual class at H

The explicit independently supplied native real-quadratic witness in
#316 is extended at the final clock. Use the same parameter \(c_*\) of
[the reviewed exact native first-return audit](../../research/independent_audits/virtual-reached-clock_20261126/NOTE.md),
§4.2: \(x_j=f_{c_*}^j(0)\), \(c_*\in(-1.79033,-1.79032)\),
\(x_6=-x_3\), \(x_3\in(1/5,1/4)\), with the primitive connected
period-three return. As established in the accepted #316 packet,
\(Q_0=[-x_3,x_3]\), \(Q_1=[x_5,x_2]\), and \(T=[c_*,x_2]\).
Here \(x_5>6/5,\ x_2<3/2\); the rotation-1/2 critical limb
contains the real interval to the right of the negative dividing fixed point.
The native critical-limb inverse on these intervals is
\(\phi(y)=\sqrt{y-c_*}\). The positive fixed point is \(\beta\);
\(\phi\) is increasing, takes \([x_2,\beta)\) into \((x_2,\beta)\),
and \(\phi(x_5)>x_2\) from the certified bounds.
Consequently every \(Q_j=\phi^j(Q_0)\) for \(j\ge2\) is a nondegenerate
real interval outside \(T\), lying in \(D\). There are two primitive
cycle members in \(D\), so choose the actual occupancy bound \(b=2\),
\(H=4\). The ledger row does not require the separate high-type count
\(q>b\); this is the native conditional domain used in #316.

Use an ordinary polynomial-like inclusion pair over a sufficiently
large equipotential disk. Choose nearby distinct points \(u<v\)
in the interior of \(Q_4\). In a sufficiently small disk about \(u,v\),
the actual \(f^4\) is univalent (all earlier orbit points on these
selected inverse intervals are noncritical), real-symmetric, and the
pulled carrier is locally a real interval because \(f^4(u),f^4(v)\)
are interior points of \(T\). The open upper semicircle of diameter
\([u,v]\) therefore avoids the pulled carrier and gives a proper
restriction with two actual inner ideal ends. To realize it as one
component of an actual target path restriction, extend it by two disjoint
lower semicircles joining \(v\) to \(t_1\) and \(u\) to \(t_2\), where
\(t_1<t_2<x_2<u<v\) and \(t_1,t_2\) are interior points of \(T\).
The lower semicircles are nested, and the three open arcs avoid
the original real carrier. A sufficiently large equipotential disk
contains all arcs and the indicated neighborhood in its depth-four
preimage. The target crosscut is proper in the old complement;
the two pulled-carrier points \(u,v\) delimit the selected open
component in the new complement. Orient its specified deep end at \(u\).
Since \(M_k=f^k\) on this inclusion tower, its exact footprints are
\(J_k=\{f^k(u)\}\subset Q_{4-k}\) for every \(0\le k\le4\).
In particular \(a\notin J_4\), and all contacts and root contact hold.
This is a source-level actual nonvacuity witness, not an assertion
that this semicircle occurs in a prescribed Wave execution.
It is an extension of the geometric witness in #316, not an assumption
of a still-open ledger row.

The [Lean module](../../formalization/weighted/StationaryDepthHSelection.lean)
registers three theorems. We rely on repository CI because local Lean
and a networked checkout are not available here.

## Dependencies

The two proved canonical chains
KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN and
KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN,
KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH,
PQL_ITERATE_FILLED_GRAPH_NATURALITY, KKL_NATIVE_TERMINAL_HUBBARD_TREE,
KKL_PRIMITIVE_ROTATION_LIMB_CYCLE_DATA and
TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS as used in #316.
The native example reuses the reviewed #316 and #160 source construction.
No open hypothesis is used except the explicit B_H in the assembly theorem.

## Boundary

Record A_H as proved, B_H as open, and DEPTH_H as their proved reduction
subject to review. Do not change the separate strict-prefix COMPLEMENT
row. This is an exact terminal-depth ledger application of an existing
unrestricted theorem, not a novelty claim about that induction.
No complete DEPTH_H proof, no actual Wave execution, no incoming anchor,
no MLC claim. No status record or workflow edits.

## Attribution

Kahn–Kapiamba–Lyubich, arXiv:2606.27272v1, §2 and Lemma 6.31;
the merged #316 proof and #160 witness; prior #194, #212, #245 and
#321 (especially its referee's unrestricted-depth observation).
AI GPT-6.2; no human review.
