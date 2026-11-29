---
ledger: H1_CELL_TREE_EXTRACTION
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h1-native-tip-localization-20261129"></a>

# Enlarged physical carrier at the exact 3/9 tip

## Claim

Continue #318 on its exact head. For the actual parameter and its physical nine-phase inventory, the entire noncentral terminal phase D_j is disjoint from the ninth preimage of the spine for 1 <= j <= 8. The localization cannot retain even one point from such a phase.

There is a concrete alternative physical carrier: the component through zero of the eighteenth preimage of the forward-invariant real hull L=[c,f(c)]. It is compact, connected, forward invariant, contains the old real hull and the whole ninth-preimage cross, and lies in the actual filled Julia set. It is full in the actual Julia set using the same empty-interior input as #318. There is an actual injective continuous lift of the entire imaginary arm through a positive regular precritical point strictly inside K9. Its noncentral points escape the ninth preimage. The same terminal atom is an exact ambient connected component of every finite ninth-return pullback of the nine-phase inventory.

This is a draft physical construction, not a completed native H1 instance. The Lean statements are in TipNativeLocalization.lean; no local Lean or repository checkout is available.

## Evidence

### Exact physical localization

The identity f^9(D_j)=D_j follows from f^9(K9)=K9 by commutation of iterates. As D_j is disjoint from I for j=1,...,8, it is disjoint from f^{-9}(I). This rules out ninth localization for any carrier containing one of these physical phase points, in particular any carrier retaining a positive consecutive physical orbit horizon.

Let b=P18=-P9>0. The intermediate value theorem between R9(0)=-b and R9(b)=b supplies u in (0,b) with R9(u)=0. The eight signed intermediate bounds in #318 exclude critical encounters before time 9. The inverse itinerary lifts the whole imaginary axis: starting with delta(t)=it at time 9, lift each previous stage by the principal square root of delta(t)-c with the sign of its real anchor. At t=0 the argument is strictly positive, and at t != 0 it is nonreal since a real point has a real forward orbit. Thus the argument avoids the square-root cut at every stage; all the lifts are continuous on the entire parameter line. The resulting gamma satisfies f^9(gamma(t))=it and gamma(0)=u. It is injective by the displayed identity and nonreal off its anchor. In particular gamma(t) cannot lie in f^{-9}(I) for t != 0. Reflection -gamma is the corresponding lift at -u.

Theorem actual_global_ninth_atom uses #318's exact central cross and its exact preimage of K9, with no localization imposed on the connected component of f^{-9}(K9). By the component-pullback-composition theorem, and the exact terminal component of S, K9 stays the entire connected component of (f^9)^{-n}(S) at every one of its points for every n. This proves atomic isolation for an actual much larger inverse set.

### Enlarged physical carrier and finite tree quotient (written argument; kernel verification below)

Use C=component_0(f^{-18}(L)), A=C intersect f^{-18}(S). The real hull lies in C because it is connected and invariant. The old cross lies in C because its ninth image is in I contained in L. The new arc gamma([-s,s]) lies in C because its ninth image is the old imaginary arm; its anchor belongs to K9. Its reflected arc lies in C by evenness and the same connectedness argument. Since f commutes with its eighteenth iterate and L is invariant, f(C) is connected in f^{-18}(L) and meets L, proving forward invariance. Compactness follows from polynomial properness and closedness of components. Complete invariance of the filled Julia set places C inside it. The accepted Misiurewicz empty-interior fact and quadratic_filled_compact_subcarrier_full give fullness in the Julia set. The same commuting argument makes A compact and forward invariant. The new enlargedInventory_compact and enlargedInventory_forward declarations encode those assertions.

Here is the finite-tree argument on this physical carrier, using the same polynomial-preimage topology as accepted #155, §5, not a separate model tree. Cut L at its endpoints, all finite critical values of f^18, and every forward orbit of these values and endpoints. These form a finite set: all are critical-orbit points, and the exact critical orbit is preperiodic. Over each resulting open interval every preimage branch is univalent and extends to the endpoint by the local polynomial power form. There are at most 2^18 such arcs per interval. Thus f^{-18}(L) is a finite embedded graph, and C is a connected subgraph. It contains no simple closed curve: such a curve would bound a nonempty open disk in the filled Julia set, by fullness, contradicting empty interior. Therefore C is a finite tree.

Collapse exactly the connected components of A and no other points. One explicit construction chooses an interval coordinate on each of the finitely many graph edges and integrates the distance in that coordinate to the closed edge trace of A (use the constant weight 1 on an empty trace). Identify zero-length edges and glued endpoints as prescribed by the original tree. Each fiber is connected, and two different points are identified exactly if their unique joining tree arc lies entirely in A. The result is a finite tree, since every edge gives a closed interval or a point and the contractions cannot create a cycle. This is a continuous onto quotient with compact connected fibers, hence upper semicontinuous. The map f descends continuously: it takes a connected subset of A to a connected subset of A. For a finite invariant subdivision, mark the images of all the original preimage-graph vertices and the original finite marking from #318, and their finite forward orbits. The graph vertices are eventual preimages of the finitely many marked postcritical points; hence their forward orbits are finite. Every branch vertex and leaf of the contracted graph is represented by one of these vertex images. Consecutive vertices give a finite graph subdivision and f sends its vertices to vertices. This supplies continuous cellular dynamics, not a uniform bound in the native cell count.

The central fiber is exactly K9: the ambient component theorem actual_terminal_pullback_isolation at n=2 applies to f^{-18}(S), and K9 is in C. This is assembled as actual_enlarged_terminal_atom. The declaration actual_eighteen_critical_on_terminal identifies the exact three real critical points of the eighteenth iterate along K9. Locally along K9, f^18 has exactly the three critical points 0,u,-u, all simple as critical points of f^18. Indeed f^9 has only 0 critical there by the intermediate signs, and its strict monotonicity on either half gives exactly two preimages of 0 in K9. Each simple critical point gives two transverse inverse arcs, as all its images are strictly inside L. All other points of K9 are regular; near them the real inverse arc is the only inverse of L, by real symmetry and local injectivity. At each endpoint there is one real continuation; at the three interior critical points there are two off-real continuations. This is exactly eight branches at the central atom. All are distinct components outside K9 because C is a tree; two different such branches joining outside would give a cycle. No one is absorbed into A's central component by the proved exact component identity. The original endpoint and critical crosscut germs now lie in separate local sectors: the two new off-real branches at each of +/-u divide each of the four previous quadrants into the sector incident to the corresponding endpoint and that incident to zero. This is physical cyclic separation on the enlarged carrier, not a claim that the native proof needs precisely these eight sectors. The full graph and quotient proof in this paragraph is written, not yet a Lean theorem.

## Dependencies

The earlier #318 polynomial constructions and the accepted direct-decoration realization #155; the polynomial properness and component-composition theorems in the existing weighted project. For the written finite graph argument use the elementary local polynomial power form (QuadraticPowerNormalForm) and the same preimage-tree argument in #155. The empty-interior input is the accepted source-specific Misiurewicz classification, not an assumed general MLC theorem.

The open VIRTUAL_ROOT_CARRIER_SEPARATION row depends on H1_CELL_TREE_EXTRACTION and cannot be assumed. The open proof-use and stage-alignment rows cannot be used to identify these intrinsic physical germs with native Wave gates. The open VIRTUAL_CANTOR_PACKAGE_REALIZATION and VIRTUAL_WAVE_HORIZON_CERTIFICATE likewise cannot supply an unstated native block datum.

## Boundary

Native gate necessity, admissibility of this enlargement in the intended virtual block, the original usable translation-cell count and universal incidence remain unproved. Dudko's virtual interval ends before the final satellite copy whose decoration contains the primitive copy; the direct-decoration certification does not establish membership in a native virtual scale. Absence of a proof of universal ninth localization by itself does not supply a native admissible carrier. Neither the finite graph quotient nor the eight-sector calculation in the written argument has been kernel-assembled as a finite ribbon-tree theorem. Original cluster preservation beyond the terminal atom must still be audited for the enlarged inventory, and proof-used ambient remainder and all native gate/cell incidences remain open.

No ledger change, counterexample to H1, or strict native case decomposition is claimed. Leave the PR in draft until these native identifications and proof obligations are resolved. No local Lean executable or local checkout was available; CI must verify the Lean declarations.

## Attribution

OpenAI ChatGPT GPT-6.2. The exact physical phase and cross constructions are credited to #318; source realization to #155 and the cited primary authors. No mathematical priority or independent human verification is claimed.
