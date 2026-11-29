---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h4-thurston-stride-rigidity-20261128"></a>

# Arbitrary-stride ordinary Thurston pullback cannot descend to a lossy marked factor

## Claim

The exact ledger target H4_RIGIDITY is:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

The [maintainer's verdict on #292](https://github.com/dovvnloading/loops-research-archive/pull/292) rules out the lossy deterministic factor of the ordinary two-fold pullback that preserves the normalized even-mark readout. It leaves other strides open. This packet rules out the analogous proper factor for **every integer stride \(r\ge2\) with \(m>2^{r-1}\)** at every quadratic center of exact critical period \(n=rm\).

In the full marked moduli chart normalized at the critical point, critical value and infinity, write \(\sigma\) for the ordinary local Thurston pullback, \(\tau=\sigma^r\), and define
\[
 F_r(x)=\left(\frac{x_{rj}}{x_r}\right)_{0\le j<m}.
\]
Let \(U\) be an open neighborhood of the center on which \(\tau\) is defined. For any set \(S\) and functions \(E:U\to S\), \(D:S\to\mathbb C^m\), \(H:S\to S\), suppose
\[
 D(E(x))=F_r(x),\qquad E(\tau x)=H(E(x))
\]
whenever both sides are defined. Then \(E\) is injective on some smaller open neighborhood of the center, on the full finite marked configuration. The finite statement is stronger: two valid marked-cover histories agreeing at their normalized stride readout at \(m+1\) successive \(r\)-step states have identical initial full finite markings, independently of all inverse-branch choices. The finite theorem and factor-state implication are proved in Lean; the identification with the local Thurston chart is the written argument below.

Examples of the new range: stride 3 with \(m\ge5\), stride 4 with \(m\ge9\), stride 5 with \(m\ge17\). The result is not restricted to dyadic strides or a selected combinatorial type. It does not claim that \(m>2^{r-1}\) is necessary. This is a route obstruction, not a closure of H4.

## Evidence

The candidate and source screen were committed before the first Lean source: [candidate](https://github.com/dovvnloading/loops-research-archive/commit/0a294d4c2c3f29bd38307a927c2df73559b5ccc2), [screen](https://github.com/dovvnloading/loops-research-archive/commit/e63f0b63c821b1d90c5174473ae5a466c9c8e7b5), [first formalization](https://github.com/dovvnloading/loops-research-archive/commit/a74b853fa3efc1ce566c401a29f6d96dcc32ca92).

### Classical screen before any Lean source

* Sarah Koch, [Teichmüller theory and critically finite endomorphisms](https://people.math.harvard.edu/~kochs/endo.pdf), Adv. Math. 248 (2013), 573–617, introduction and Theorem 5.17, gives the full marked moduli-space inverse to ordinary Thurston pullback and its algebraic extension. This is the source of the normalized cover equations. The result does not identify a factor preserving a proper cyclic submarking.
* Buff–Epstein–Koch–Pilgrim, [On Thurston's pullback map](https://arxiv.org/abs/1104.2981), §2 and Proposition 5.1, gives functorial pullbacks with specified marked sets and a sufficient factorization/rank bound for certain decompositions retaining critical values. The global r-th iterate has all first r critical values, not just the r-th one. A direct appeal to functorial forgetting is unavailable, but that fact alone is not a proof of the arbitrary-factor no-go.
* Ritt (1922), Engstrom (1941) and the equal-degree polynomial decomposition theorem concern equality of compositions up to affine changes between layers. See [Giesbrecht, Some Results on the Functional Decomposition of Polynomials](https://cs.uwaterloo.ca/~mwg/files/mscthesis.pdf), §1.6, and the classical theorem overview in [Bavula (2010)](https://doi.org/10.1016/j.jalgebra.2010.06.003). A candidate consisting solely of uniqueness of a normalized quadratic decomposition is discarded as classical. The retained theorem is a dynamical no-go for arbitrary deterministic factors: the cyclically retained chart at *two* endpoints yields a polynomial identity despite independently forgotten input and output scales; the normalized decomposition peels all but the final input rescaling; consecutive blocks recover the missing scales and then all finite labels. Ritt's theorem neither asserts that the prescribed submarking determines such a polynomial identity nor gives the factor obstruction.
* Buff–Epstein–Koch, [Eigenvalues of the Thurston operator](https://public.websites.umich.edu/~kochsc/eigenvalues.pdf), is not an input; the already-classical uniform spectral-gap obstruction is not claimed.
* Merged PR #292 proves the route dead for stride 2 with m >= 3. It does not address stride r >= 3. The intended statement below includes all these higher strides with m > 2^(r-1), a concrete sufficient condition, not an assertion of sharpness.

New candidate retained: for every r >= 2 and m > 2^(r-1), equality of the prescribed normalized r-stride marking at m+1 consecutive r-step states of any two actual finite marked-cover histories forces equality on the full initial cyclic marking. Consequently every deterministic local factor retaining that readout at a center of exact critical period r*m is injective on a smaller neighborhood. No continuity of the encoder or inverse-branch selection is assumed. The threshold is the exact elementary degree bound for the nested cover polynomial in the square of its last variable; it is not an abstract sampling assumption. This specific arbitrary-stride no-go and finite all-branch implication are not results asserted by the classical sources above. No exhaustive priority claim.

A later source refinement identifies the precise classical lemma as Ghioca–Tucker–Zieve, [Intersections of polynomial orbits, and a dynamical Mordell–Lang conjecture](https://sites.lsa.umich.edu/zieve/wp-content/uploads/sites/822/2026/03/mordell-lang.pdf), Lemma 2.3: equal right-factor degrees in a composition identity force affine equivalence, attributed to Ritt in characteristic zero. This confirms that the algebraic peeling by itself is not a novelty claim. The dynamical input to the new theorem is (2)–(3) below and the full finite marking recovery (5). Ramadas, [Thurston obstructions and tropical geometry](https://doi.org/10.1112/blms.70102), §§4.2, 6.2, treats the full pullback/forgetful construction and its compactification, not this proper cyclic quotient factor obstruction.

### The actual normalized cover and its composition

Let \(x^{[0]},\ldots,x^{[r]}\) be a chain of full configurations for a single ordinary topological quadratic cover with exact cyclic marking of length \(n\). Every configuration has distinct labels \(0,\ldots,n-1\), normalized at label 0, label 1 and infinity, with \(x^{[t]}_0=0,\ x^{[t]}_1=1,\ x^{[t]}_n=0\). Set
\[
 a_i=x^{[i]}_2-1,\qquad
 g_i(z)=a_i z^2+1,\qquad 0\le i<r.
\]
The marked-cover equations are
\[
 g_i(x^{[i+1]}_j)=x^{[i]}_{j+1},\qquad j<n. \tag{1}
\]
Here \(a_i\ne0\) by distinctness. These are the actual normalized ordinary pullback equations: the source critical point is 0, its target critical value is 1, infinity is totally invariant, and the image of label 1 determines the coefficient. This was established in the written chart identification in [#288](https://github.com/dovvnloading/loops-research-archive/pull/288). It is independent of the parity of the period. At a center of \(f_c(z)=z^2+c\) with exact period \(n\), the fixed configuration has coordinates \(x_j=f_c^j(0)/c\), and \(x_2-1=c\). The Lean theorem actual_center_cycle checks this identification for arbitrary \(n>2\).

Put \(k=r-1\). The block polynomial in a square variable is defined recursively by
\[
 P_{a,0,q}(u)=a_0q u+1,\qquad
 P_{a,k+1,q}(u)=a_0P_{\mathrm{shift}(a),k,q}(u)^2+1.
\]
Thus \(P_{a,k,1}(z^2)=g_0\circ\cdots\circ g_{r-1}(z)\). Its exact degree in \(u\) is \(2^k\) if the coefficients and \(q\) are nonzero, and \(P_{a,k,q}(u)=P_{a,k,1}(qu)\). These are blockPoly_degree and blockPoly_eval_scale. Successive applications of (1) give
\[
 P_{a,k,1}((x^{[r]}_j)^2)=x^{[0]}_{j+r}\qquad(j+r\le n). \tag{2}
\]
This is block_eval. The polynomials concern deformations of **one marked topological cover**, not the difference of two critical orbits of parameter maps.

### Endpoint scale recovery

Take a second valid chain \(X^{[0]},\ldots,X^{[r]}\) with coefficients \(b_i=X^{[i]}_2-1\). Suppose the normalized stride readouts agree at both ends. Put
\[
 s=X^{[0]}_r/x^{[0]}_r,\qquad t=X^{[r]}_r/x^{[r]}_r.
\]
Both are nonzero. The readout equalities imply
\[
 X^{[0]}_{rj}=s x^{[0]}_{rj},\qquad X^{[r]}_{rj}=t x^{[r]}_{rj}
\]
for \(0\le j\le m\), including the closing mark (both zero). For \(u_j=(x^{[r]}_{rj})^2\), equation (2) gives
\[
 P_{b,k,t^2}(u_j)=sP_{a,k,1}(u_j).
\]
All \(m\) values \(u_j\), \(0\le j<m\), are distinct: an equality of two squares would, by (2), identify the initial labels \(r(j+1)\) and \(r(\ell+1)\), which are distinct even when one is the closing label. Both polynomials have degree \(2^k<m\). Hence their difference vanishes identically:
\[
 P_{b,k,t^2}=sP_{a,k,1}. \tag{3}
\]
This proves stride_polynomial_identity with the explicit cardinality bound from the actual marked labels. It does not assume a separation, stability, metric, or sampling criterion.

We need a rigidity specific to the normalized shells. If \(a,b,s\ne0\), \(P\) is nonconstant, and
\[
 aP^2+1=s(bQ^2+1),
\]
choose \(v\ne0\) with \(a v^2=sb\). Then
\[
 a(P-vQ)(P+vQ)=s-1.
\]
If \(s\ne1\), both factors have degree zero because their product is a nonzero constant. Their sum \(2P\) would have degree zero, a contradiction. Thus \(s=1\). The integral-domain property gives \(P=vQ\) or \(P=-vQ\); changing the sign of \(v\) absorbs the latter case. This is scaled_shell. At the innermost shell, proportional linear polynomials with constant term 1 have proportionality 1, and their linear coefficients agree. Induction on the number of shells therefore yields:
\[
 s=1,\qquad b_i=a_i\ (0\le i<k),\qquad b_k t^2=a_k. \tag{4}
\]
These are blockPoly_scaled_rigidity and stride_recovers_coefficients. The key information is that the initial scale and all outer coefficients are determined by the two endpoints, independently of choices of square roots at any intermediate step; the sole remaining coefficient ambiguity is the explicitly displayed terminal scale.

This provides a direct one-block no-go for the unaugmented higher-stride quotient: near a center, multiplying all nonzero stride marks by a common scalar close to 1 leaves the normalized readout fixed and changes its initial absolute scale. The finitely many inequalities between marks persist. Equality of the terminal readouts would force the initial scale to agree by (4), which is impossible. The stronger all-factor result follows next.

### Recovering the entire marking and excluding every lossy refinement

Consider \(m\) consecutive \(r\)-fold blocks, with two histories having equal normalized readouts at times \(0,\ldots,m\). By (4) their first stride marks and their outer \(k\) coefficients agree at every block input \(0\le h<m\). At \(h+1<m\), the terminal scale \(t\) of the block beginning at \(h\) is also 1 by (4) for the next block. Therefore **all** \(r\) coefficients agree for each \(h+1<m\). This argument is an exact comparison of the normalized marked-cover equations; no estimate on the number of blocks or rates of convergence is assumed.

At every input \(h<m\), the first \(r\) labels \(0,\ldots,r-1\) agree: labels 0 and 1 are the anchors; label \(\ell\ge2\), \(\ell<r\), is the value of the first \(\ell-1\) normalized quadratics on the intermediate label 1. The latter coefficients are among the common outer coefficients in (4). This is first_block_eq.

Writing \(x^h\) and \(X^h\) for the block endpoint markings, we prove
\[
 x^h_{rj+\ell}=X^h_{rj+\ell}\quad
 (h+j<m,\ 0\le\ell<r). \tag{5}
\]
For \(j=0\) this is the preceding first-block equality. If \(h+j+1<m\), the induction hypothesis at time \(h+1\) for label \(rj+\ell\) gives equality of the terminal mark. All block coefficients at time \(h\) agree, so applying (2) for this label proves equality at input label \(r(j+1)+\ell\). This proves (5). Taking \(h=0\) and Euclidean division of each \(0\le i<rm\) by \(r\) gives equality of every initial full finite label. The Lean theorem stride_word_recovers_marking proves exactly this implication.

For arbitrary deterministic states \(s_h,S_h\) with common update \(H\), common readout \(D\), and equal initial states, induction gives equality of states and hence of the prescribed normalized readouts through time \(m\). The previous theorem then implies equality of the initial markings. This is stride_factor_lossless, and is stronger than a dimension obstruction or a theorem about a selected encoding: no regularity or coordinate structure of the state set is assumed.

At an actual center the ordinary local branch is holomorphic and fixes the center configuration. The normalized cover equations supply local inverse branches: for labels \(i\ge2\) the base square root is nonzero, and the anchors are fixed. Distinctness and the nonzero coefficient persist on a sufficiently small neighborhood. For any proposed factor domain \(U\), continuity and the fixed point give an open smaller neighborhood \(V\subset U\) whose first \(m\) iterates of \(\tau\) stay inside \(U\), with all constituent ordinary branches defined. Thus two points of \(V\) with equal \(E\)-state give valid finite histories and identical initial finite markings. Equality is equality in the actual normalized moduli chart. The factor is injective on \(V\).

The finite cover-chain and deterministic state results, degree, square-shell rigidity and actual fixed center normalization are Lean statements. The identification of the normalized equations with the local Thurston branch and the finite neighborhood shrinking are written mathematics, using the geometric identification already reviewed in #288 and #292, not a separate Lean formalization of Teichmüller theory.

### Lean integration and verification

The new modules [ThurstonStrideAlgebra.lean](../../formalization/weighted/ThurstonStrideAlgebra.lean) and [ThurstonStrideFactor.lean](../../formalization/weighted/ThurstonStrideFactor.lean) are registered as default weighted Lake targets with their public theorems indexed. The principal endpoints are stride_polynomial_identity, stride_recovers_coefficients, stride_word_recovers_marking and stride_factor_lossless. The construction of the actual center marking uses QuadraticEscape.orbit only, not potential or width estimates.

The local environment has no Lean/Lake executable, and a GitHub git remote lookup failed because the host could not be resolved. The unchanged repository CI compiles and audits the proof and executes the contribution checker. Source and theorem registration and proof-placeholder scans are not by themselves kernel verification; the [PR checks](https://github.com/dovvnloading/loops-research-archive/pull/296/checks) record the exact validation results. No workflow, checker or status file is modified.

## Dependencies

H4_RIGIDITY and its prerequisite H3_COERCIVITY remain open; neither is assumed. The only project import needed for the actual center is the existing QuadraticEscape.orbit definition. The algebra uses standard Mathlib complex polynomial facts (degree, root bound, integral domain and algebraic closure), not a new imported dynamical obligation. The previous merged #288 and #292 supply the reviewed geometric chart identification, not an assumption of an open ledger item. The exact target is H4_RIGIDITY, [master_transition.md, M7 Parameter rigidity](../../research/mlc_unified/master_transition.md#m7-parameter-rigidity), which permits a replacement rigidity theorem. The obstruction is to the arbitrary-stride analogue of that alternative ordinary pullback quotient route.

## Boundary

H4_RIGIDITY, H3_COERCIVITY, MBTT, H1_MARKED_CONSTRUCTION and MLC remain open. The new route-dead range is \(r\ge3,\ m>2^{r-1}\) (stride 2 recovers the previous scope). The proof neither resolves smaller retained markings \(m\le2^{r-1}\) nor claims the numerical threshold is optimal. The state readout must preserve the specified normalized cyclic submarking and the update must be deterministic; injective re-encodings are not ruled out. We do not rule out a factor with another readout, a genuinely different pullback operation, a quadratic-like restriction of the iterate, or an argument not based on such a quotient. There is no claim about parameter fibers, uniform conditioning, metric dimension or actual infinitely renormalizable limits. No ledger status change is proposed.

## Attribution

Thurston and Douady–Hubbard for ordinary pullback, Koch for the full marked moduli-space formulation, Buff–Epstein–Koch–Pilgrim for functorial pullbacks, Ritt and Engstrom for classical decomposition. Prior reviewed PRs #288 and #292 for the stride-two chart and obstruction. The arbitrary-stride nested-cover argument and formalization were developed for this packet with OpenAI ChatGPT GPT-6.2. No human mathematical review has yet taken place. No universal priority claim is made.
