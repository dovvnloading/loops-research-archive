---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h4-thurston-lossless-factor-20261128"></a>

# Any iterative refinement of the even-mark Thurston chart must be lossless

## Claim

The exact ledger target H4_RIGIDITY is:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

The maintainer's [merge comment on PR #288](https://github.com/dovvnloading/loops-research-archive/pull/288) excludes the direct two-step descent of ordinary Thurston pullback through the normalized even-mark projection without extra marking data. It explicitly leaves the extra-data route open. This packet rules out **every lossy deterministic refinement of that projection** on a sufficiently small neighborhood of any quadratic center of exact even critical period \(2m\ge6\).

More precisely, let \(\tau=\sigma^2\) be the local ordinary twice-iterated Thurston pullback in the full moduli chart with critical point, critical value and infinity normalized at \(0,1,\infty\). Set
\[
 F(x)=\left(x_{2j}/x_2\right)_{0\le j<m}.
\]
Let \(U\) be an open neighborhood of the center marking on which the local branch is defined. Let \(E:U\to S\), \(D:S\to\mathbb C^m\) and \(H:S\to S\) be arbitrary functions into/from a set \(S\). Suppose \(D(E(x))=F(x)\), and \(E(\tau x)=H(E(x))\) whenever \(x,\tau x\in U\). Then there is an open neighborhood \(V\subset U\) of the center on which \(E\) is injective as a function of the full finite marking. No continuity of \(E,D,H\), finite-dimensionality of \(S\), or choice of coordinate subset is assumed.

The stronger finite result, proved entirely in Lean, is an all-branch statement about the actual normalized cover relation: equality of \(F\) for \(m+1\) successive two-step configurations forces equality of the entire initial finite marking. The even readout and the cover relation are prescribed, not chosen to satisfy a generic reconstruction condition. An immediate special case is that retaining the original normalization scale in addition to \(F\) does not even give a one-step factor of \(\tau\).

This does not say that H4_RIGIDITY is false, or that every Thurston-based rigidity route fails. It rules out the particular reduction of the ordinary pullback to a genuinely smaller quotient carrying this readout.

## Evidence

### Candidate and classical source screen before formalization

The draft [candidate commit](https://github.com/dovvnloading/loops-research-archive/commit/a7c876aec3644da7adf2c499e512f5a22d6647a8) and [source screen commit](https://github.com/dovvnloading/loops-research-archive/commit/5f996a04cf9984483e929f920f3f1da2d9e71b55) precede the [first Lean source](https://github.com/dovvnloading/loops-research-archive/commit/e8d687ecc5c98bfb499ecfc96db1267cabcd572e).

- Sarah Koch, [Teichmüller theory and critically finite endomorphisms](https://people.math.harvard.edu/~kochs/endo.pdf), Adv. Math. 248 (2013), 573–617, introduction and Theorem 5.17, gives the full marked moduli-space inverse to Thurston pullback and its algebraic extension. The full chart formula is classical. It does not give the lossless-factor result for the specified smaller readout, arbitrary valid inverse lifts and explicit finite horizon.
- Buff–Epstein–Koch, [Eigenvalues of the Thurston operator](https://doi.org/10.1112/topo.12145), J. Topol. 13 (2020), 969–1002, studies unicritical spectra, including accumulation at the unit circle. The uniform spectral-gap route was discarded in #288.
- F. Takens, [Detecting strange attractors in turbulence](https://www.crcv.ucf.edu/gauss/info/Takens.pdf), Lecture Notes in Math. 898 (1981), 366–381, Theorem 1, is a generic delay-embedding theorem for smooth diffeomorphisms and scalar observables on compact manifolds. A generic embedding or an abstract sampling hypothesis is not the retained result. Here neither the readout nor the dynamics is generic, the chart is noncompact, the relation can be multivalued, and the all-branch coefficient recovery is exact. The theorem is not a direct instance of Takens.
- The merged [PR #288](https://github.com/dovvnloading/loops-research-archive/pull/288) proves first-even scale recovery from two normalized retained configurations. Its endpoint does not recover the odd labels or decide whether an arbitrary enriched state can be a proper quotient. The new argument proves the intermediate coefficient recovery and then the entire finite marking.

No claim of universal priority is made. These comparisons were performed before formalization. The general logical observation that a lossless readout forces a factor to be injective is not the novelty; the exact algebraic recovery of every finite label for this prescribed ordinary pullback is.

### Actual configuration and cover equations

Write \(n=2m\). The normalized finite labels \(x_0,\ldots,x_{n-1}\) are distinct with \(x_0=0,\ x_1=1\), and \(x_n=x_0\). Infinity is fixed. The source and target configurations \(x,y\) of a pullback satisfy
\[
 (x_2-1)y_i^2+1=x_{i+1},\quad 0\le i<n. \tag{1}
\]
Indeed the normalized quadratic cover has critical point 0, critical value 1 and totally invariant infinity; its value at 1 fixes the coefficient \(x_2-1\). The actual center \(f_c(w)=w^2+c\) is normalized by \(w/c\). At its fixed marking \(x_i=f_c^i(0)/c\), the coefficient is \(c\), and (1) holds with \(y=x\). The merged module proves this as actual_center_fixed. The normalization and local branch identification are detailed in the earlier [note](../h4_thurston_even_forgetting_20261128/NOTE.md).

All labels below are deformations in this one marked cover system, not critical orbits of different parameter maps. No projective jets, transport identities for parameter critical orbits, or two-generator intertwining equations are used.

### New two-square coefficient recovery

If \(u,v\in\mathbb C\) are nonzero and distinct and
\[
 (du+1)^2=(Du+1)^2,\qquad
 (dv+1)^2=(Dv+1)^2,
\]
then \(d=D\). Otherwise factor both square differences and cancel \((d-D)u\) and \((d-D)v\). The remaining equalities give \((d+D)u+2=(d+D)v+2=0\). Since \(u\ne v\), subtraction gives \(d+D=0\), contradicting \(2=0\). This is coefficient_from_two_squares in Lean.

Consider two valid chains \(x\to y\to z\) and \(X\to Y\to Z\). Assume the **absolute** even marks agree in both the initial and final full normalizations:
\[
 x_{2j}=X_{2j},\qquad z_{2j}=Z_{2j}\quad(0\le j<m).
 \tag{2}
\]
In the first pullback \(x_2=X_2\), and the coefficient \(s=x_2-1\ne0\). Applying (1) at labels 3 and \(n-1\) gives
\[
 y_3^2=Y_3^2,\qquad y_{n-1}^2=Y_{n-1}^2
\]
because \(x_4=X_4,\ x_n=X_n=0\). In the second pullback set
\[
 d=y_2-1,\quad D=Y_2-1,\quad u=z_2^2,\quad v=z_{n-2}^2.
\]
The output even equalities and (1) give
\[
 (du+1)^2=(Du+1)^2,\quad (dv+1)^2=(Dv+1)^2.
\]
Both \(u,v\) are nonzero, and \(u\ne v\) because \(du+1=y_3\) and \(dv+1=y_{n-1}\) are distinct valid labels (\(n\ge6\)). Hence \(d=D\), or \(y_2=Y_2\). This is intermediate_scale_eq, proved for all lift choices.

Once \(x_2=X_2,\ y_2=Y_2\), the two actual cover equations give
\[
 z_i=Z_i\ \Longrightarrow\ y_{i+1}=Y_{i+1}\
 \Longrightarrow\ x_{i+2}=X_{i+2},\qquad i+1<n. \tag{3}
\]
This is recover_two_labels_later. It is a label relation in the covering chart, not an identity expressing the difference of two parameter critical orbits.

In particular \(z_1=Z_1=1\). Equations (2)–(3) force \(x_3=X_3\). Therefore, if \(x\) and \(X\) have equal absolute even marks but different marks 3, their twice-pulled-back absolute even charts differ, regardless of lifts. This is an immediate written corollary of the Lean declarations intermediate_scale_eq and recover_two_labels_later (specialize the latter at label 1). To apply it locally, vary only mark 3 near any center marking, leaving all other marks fixed. The finitely many marked inequalities persist and both inverse lifts exist near the fixed configuration. This kills the simplest proposed repair of #288, even before the more general factor theorem.

### Full finite marking recovery

Let \(x^t,X^t\), \(0\le t\le m\), be two sequences of valid full configurations with intermediate \(y^t,Y^t\), \(0\le t<m\), satisfying the two copies of (1) at each step. Suppose
\[
 F(x^t)=F(X^t)\quad(0\le t\le m). \tag{4}
\]
The merged theorem two_step_recovers_first_even applied at each \(0\le t<m\) yields \(x^t_2=X^t_2\). Thus (4) implies equality of the **absolute** even marks at every \(t<m\). At every \(t+1<m\), the new intermediate_scale_eq gives \(y^t_2=Y^t_2\).

We claim the triangular equality of odd labels:
\[
 x^t_{2j+1}=X^t_{2j+1}\quad(t+j<m).
 \tag{5}
\]
At \(j=0\) this is the anchor 1. If \(t+j+1<m\), the induction hypothesis at \(t+1,j\) gives equality of the output label \(2j+1\). Both coefficients coincide at step \(t\), so (3) gives equality of the input label \(2j+3\). This proves (5). At \(t=0\), all odd labels are covered, and we already have all even labels. Thus the two initial full markings agree on every genuine finite label \(0\le i<n\). This is even_word_recovers_full_marking and retained_word_recovers_full_marking. The Lean Config structure uses a natural-number-indexed function, so the conclusion correctly identifies exactly the finite marking, not unused values outside the chart. Function extensionality on the finite label set identifies these coordinates; no assertion is made about values outside that set.

The horizon \(m+1\) is an upper bound. No optimality or uniform metric conditioning is claimed.

### All deterministic augmented factors must be injective locally

Take arbitrary states \(s_t,S_t\in S\) satisfying \(s_{t+1}=H(s_t)\), \(S_{t+1}=H(S_t)\) and \(D(s_t)=F(x^t),D(S_t)=F(X^t)\). If \(s_0=S_0\), induction gives equality of their retained words. The all-branch theorem therefore gives equality of the entire initial finite marking. This is equal_factor_states_force_same_marking. Crucially, it imposes neither a particular encoding nor regularity of the state, and uses the proved concrete chart recovery, not an assumed injectivity or trivial-fiber premise.

At an actual quadratic center the local ordinary Thurston branch is holomorphic and fixes the center marking. For completeness, its coordinate representatives exist near the fixed marking by choosing the square root in (1) through each of the nonzero base values for \(i\ge2\); the two anchors are fixed. Distinctness and nonzero coefficients persist in a small neighborhood, and the finitely many compositions up to \(2m\) ordinary pullbacks are defined on a smaller open neighborhood. If \(U\) is the proposed factor domain, take \(V\) to be a sufficiently small open neighborhood of the fixed marking with \(\tau^t(V)\subset U\) for \(0\le t\le m\), using continuity and the fixed point. For \(x,X\in V\), the actual histories supply the finite chains and \(s_t=E(\tau^t x),S_t=E(\tau^t X)\). Therefore \(E(x)=E(X)\) forces equality of every finite label, which means equality in the normalized moduli chart. Hence \(E|_V\) is injective.

The finite-history implication, all-branch coefficient recovery, and equality of the genuine finite coordinates are Lean statements. The identification with the local Teichmüller/moduli branch and the shrinking of \(U\) are written mathematics, not an independent formalization of Teichmüller theory. They use the already reviewed geometric identification from #288 and continuity of the local branch.

### Lean integration

[ThurstonLosslessFactor.lean](../../formalization/weighted/ThurstonLosslessFactor.lean) imports the merged ThurstonEvenForgetting module. The key declarations are:
- coefficient_from_two_squares, lifted_square_eq, intermediate_scale_eq: new exact coefficient recovery.
- recover_two_labels_later, even_word_recovers_full_marking, retained_word_recovers_full_marking: complete finite recovery.
- equal_factor_states_force_same_marking: obstruction to any lossy deterministic refinement.

All 10 public declarations are registered in the existing weighted Lake default targets and theorem/source indices with the same registration edits performed by lean-add. The local environment has no Lean/Lake executable and GitHub DNS lookup fails; the repository's existing CI performs the actual kernel compilation and transitive axiom audit. No proof placeholders, new foundational assumptions, ledger modifications, workflow modifications, or checker changes were introduced. See [PR checks](https://github.com/dovvnloading/loops-research-archive/pull/292/checks) for the exact proof revision and validation results.

## Dependencies

H4_RIGIDITY is open, and so is its prerequisite H3_COERCIVITY. Neither is assumed. The merged #288 is used for its proved Lean theorem two_step_recovers_first_even, plus the chart normalization and equality results. It is reviewed and merged, without changing the ledger status of H4_RIGIDITY. The new source depends only on the merged proof and Mathlib's standard complex algebra and natural-number arithmetic. There is no new imported dynamical obligation.

The target is the exact H4_RIGIDITY statement above and [M7 Parameter rigidity](../../research/mlc_unified/master_transition.md#m7-parameter-rigidity), which explicitly permits a replacement rigidity theorem. This packet proves a stronger no-go for the particular alternative full ordinary pullback descent explored in #288. It does not treat the archive's marked width, collar, carrier, wave or telescope machinery.

## Boundary

The H4_RIGIDITY statement itself, H3_COERCIVITY, MBTT, H1_MARKED_CONSTRUCTION and MLC remain open. The result rules out a **genuinely lossy deterministic factor retaining F** of the ordinary twice-iterated pullback near exact even-period centers. Additional information can make a factor work only if it distinguishes the entire finite marking on the stated neighborhood; an injective re-encoding is not ruled out. This does not exclude a factor not reading out F, a different pullback/renormalization on a quadratic-like restriction, an evolution with external nondeterministic state, or a rigidity method not using such a quotient. The horizon depends on the period. No uniform quantitative estimates, analytic degeneration theorem, parameter-fiber conclusion, or mathematical priority claim is made. No ledger status change is requested.

## Attribution

Thurston and Douady–Hubbard for ordinary pullback and quadratic dynamics; Koch for moduli-space formulation; Buff–Epstein–Koch for spectral work; Takens for the distinct generic delay-embedding theorem; merged PR #288 for the first-even scale obstruction. The two-square coefficient recovery and triangular finite-label argument were developed in this packet with ChatGPT GPT-6.2. No human mathematical review has yet been performed.
