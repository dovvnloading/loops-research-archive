---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="h4-thurston-even-forgetting-20261128"></a>

# The forgotten normalization scale cannot descend through two Thurston pullbacks

## Claim

The exact ledger statement is:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

This packet kills one concrete alternative route to that statement: **take the ordinary Thurston pullback at centers, iterate it twice, and descend to the moduli of every second critical-cycle mark by forgetting the odd marks, so that a period-halving renormalization can be studied on the resulting smaller marked space.** No such local descent exists at any quadratic center of exact even period \(2m\ge6\), even as a set-theoretic function, with the specified forgetful map. In fact the obstruction holds for every choice of the two inverse branches on any two valid marked configurations with matching retained ratios and different original first-even marks.

The result is an obstruction to the stated direct forgetting operation, not to Thurston's theorem, renormalization, or H4 in general.

## Evidence

### Candidate and classical screen before formalization

The [initial candidate commit](https://github.com/dovvnloading/loops-research-archive/commit/7d1eaaa496f97544a8bc907f29704b69658e9bb4) opened the draft before proof work. The [classical screen and stronger exact candidate](https://github.com/dovvnloading/loops-research-archive/commit/1fd0a9df32d09df632ce9dd4d181f33872643f39) preceded the first Lean source commit.

- Buff–Epstein–Koch, [Eigenvalues of the Thurston operator](https://doi.org/10.1112/topo.12145), J. Topol. 13 (2020), Theorems 1.4–1.5: eigenvalues of the finite unicritical pullback accumulate at the unit circle. A global period-uniform spectral gap is already excluded and was discarded.
- Koch, [Teichmüller theory and critically finite endomorphisms](https://people.math.harvard.edu/~kochs/endo.pdf), Adv. Math. 248 (2013), 573–617, introduction and Theorem 5.17: for the relevant periodic critical points the inverse of pullback in the full moduli chart has an algebraic extension. This does not assert descent of the twice-iterated local inverse under forgetting half the marks.
- Buff–Epstein–Koch–Pilgrim, [On Thurston's pullback map](https://people.math.harvard.edu/~kochs/ThurstonMap.pdf) (2009), introduction, and Filom, [On the Rank of the Thurston Pullback Map](https://doi.org/10.1093/imrn/rnac305), IMRN (2023), address full marked pullback and differential rank. The precise finite recovery statement below concerns two output configurations and is stronger than failure of infinitesimal descent. No spectral/rank theorem implies it merely by specialization.
- Ordinary functorial forgetting when the retained marking contains all critical values cannot be applied: the global second iterate has critical values at both the first and second critical-cycle marks (and infinity), and the first mark is omitted. This alone is not a proof of nonfactorization. We prove exact nonfactorization, uniformly in the number of marks and for all square-root lift choices. No priority claim is made beyond the checked literature.

### The actual normalized chart

Let \(f_c(w)=w^2+c\), with critical point of exact period \(n=2m\), \(m\ge3\). Thus \(c\ne0\) and the \(n\) finite marks \(f_c^i(0)\), \(0\le i<n\), are distinct. Normalize by the affine coordinate \(w/c\); anchors are 0, 1, infinity. At the center write \(x_i=f_c^i(0)/c\) and \(x_n=x_0=0\).

For nearby normalized target and source configurations \(x,y\), the pullback representative is a degree-two polynomial: infinity is totally invariant, the critical point is 0, and its critical value is 1. Consequently it has the form \(g(w)=a w^2+1\). The marking requires \(g(1)=x_2\), so \(a=x_2-1\). The exact cover equations are
\[
(x_2-1)y_i^2+1=x_{i+1},\qquad 0\le i<n.
\tag{1}
\]
They apply to any local Thurston branch in the marked moduli chart; selecting square-root branches through the given basepoint gives the actual local lift, not an arbitrary surrogate. At the center, \(x_2=1+c\), and (1) holds with \(y=x\). The Lean declaration actual_center_fixed proves this normalization for the archive's actual critical orbit.

The forgetful map \(F\) keeps \(0,\infty\) and \(x_2,x_4,\ldots,x_{n-2}\), then divides by \(x_2\). Its coordinates are \(x_{2j}/x_2\), \(0\le j<m\); since \(x_2\ne0\), equality is exactly the cross-multiplied SameEven predicate in Lean. This is equality of configurations of *one topological covering map under marking deformations*, not projective jets along a parameter critical orbit or a comparison of two parameters.

### Exact two-step recovery

Take valid lift chains \(x\to y\to z\) and \(X\to Y\to Z\), both satisfying (1) at each step. Define
\[
a=y_3,\quad b=y_{n-1},\quad A=Y_3,\quad B=Y_{n-1}.
\]
Put \(s=x_2-1\), \(S=X_2-1\). The first lift gives
\[
sa^2+1=x_4,\quad sb^2+1=0,
\quad SA^2+1=X_4,\quad SB^2+1=0.
\]
If \(F(x)=F(X)\), the equality \(x_4X_2=X_4x_2\) implies
\[
(A^2-1)(b^2-1)=(a^2-1)(B^2-1).
\tag{2}
\]
Indeed \(s(a^2-1)=x_4-x_2\), \(s(b^2-1)=-x_2\), and likewise for \(S\); multiply the proposed difference by \(sS\ne0\) and use the input equality.

The second lift gives, with \(d=y_2-1\), \(D=Y_2-1\),
\[
dz_2^2=a-1,\quad dz_{n-2}^2=b-1,\quad
DZ_2^2=A-1,\quad DZ_{n-2}^2=B-1.
\]
If \(F(z)=F(Z)\), the retained output equality \(Z_{n-2}z_2=z_{n-2}Z_2\) gives
\[
(A-1)(b-1)=(a-1)(B-1).
\tag{3}
\]
Square the retained output equality and multiply by \(dD\). The distinctness of the markings ensures \(a\ne1\), \(B\ne1\), \(a\ne b\) (here \(m\ge3\) matters). Factor the squares in (2), then cancel the nonzero common product in (3), to get
\[
(A+1)(b+1)=(a+1)(B+1).
\tag{4}
\]
Subtract (3) from (4): \(A+b=a+B\). Substitute back into (3), obtaining \((A-a)(b-a)=0\). Since \(a\ne b\), we get \(A=a\) and \(B=b\). Finally \(sb^2+1=Sb^2+1=0\) gives \(s=S\), since \(b\ne0\). Thus \(x_2=X_2\).

This proves the stronger all-branch scale-recovery theorem. The only input beyond elementary complex arithmetic is the actual normalized quadratic cover equation, whose derivation was given above. There is no assumption of fiber triviality.

### Local obstruction, including the geometric identification

Fix any actual normalized center configuration \(x\). In its full moduli chart, vary all even marks by the same real scalar \(t\) near 1, leaving the odd marks unchanged and keeping infinity fixed. At \(t=1\) all marked points are distinct. There are only finitely many inequalities between marks, so these persist for a sufficiently small open interval about 1; the anchors 0 and 1 remain fixed and \(X_n=0\). This continuous path has \(F(X)=F(x)\), but \(X_2=t x_2\ne x_2\) for \(t\ne1\).

For every \(i\ge2\) in (1), the square root needed at the center is nonzero: \(y_i=x_i\ne0\). There is a holomorphic local square-root branch through each of those nonzero values. The anchors require no square-root choices: \(y_0=0,y_1=1\). Therefore the finitely many lifted marks exist locally, depend continuously on the input, and remain distinct after shrinking the neighborhood. At the fixed point the first lift again equals \(x\), so the same reasoning applies to the second lift. In particular every sufficiently small rescaling along the path has actual two-step lifts, satisfying (1). This argument identifies the geometric branch using its explicit inverse-square equations; the existence of holomorphic square-root germs is ordinary local complex analysis.

Suppose a function \(H\) on a neighborhood of the retained marking satisfied \(F\circ\sigma^2=H\circ F\) in a neighborhood of the full center marking, where \(\sigma\) denotes the local Thurston pullback branch. The rescaling path lies in that neighborhood for sufficiently small \(|t-1|\), so its initial and final retained configurations would be equal to the initial and final retained configurations at \(t=1\). The exact recovery theorem forces \(X_2=x_2\), a contradiction for every \(t\ne1\). There is no such local factor. The Lean theorem no_local_even_descent proves the quantified rescaling contradiction for all choices of chains. More strongly, no_factor_on_open_marked_chart uses the actual product-topology chart: it proves that the rescaled markings are continuous and valid near the basepoint, identifies SameEven with equality of the retained normalized coordinates, and rules out every function on those coordinates on any open marked-chart neighborhood. A finite moduli chart is represented by the cylinder neighborhood in the product topology determined by its finitely many free marks. The identification of ordinary Thurston pullback with equation (1) and local holomorphic square-root branch existence are written mathematics, not a formalization of the full Teichmüller space. The formal nonfactorization itself does not assume continuity of the hypothetical factor or of the chosen lifts.

This blocks the literal route of studying a compatible sequence of ordinary two-step pullbacks on just the normalized retained cycle moduli, even at a single finite period-halving step. At least the discarded normalization scalar (or data that recover it) must be supplied; we do not claim that supplying it suffices. This is a failure of descent, not a metric, compactness or spectral argument.

### Lean and validation

[ThurstonEvenForgetting.lean](../../formalization/weighted/ThurstonEvenForgetting.lean) is in the existing weighted Lean project, registered as a default build target and indexed with the contribution. It contains:
- two_ratios_recover_marks and two_covers_recover_scale: exact algebra.
- two_step_recovers_first_even, no_two_step_even_factor and rescaling_obstructs_descent: the finite marked-cover result, including all branches.
- actual_center_fixed: the actual normalized center critical orbit satisfies the cover equations.
- no_local_even_descent: failure of local factor on every interval of rescalings.
- sameEven_iff_retained_eq, rescaledMarks_continuous, rescaledMarks_one, eventually_all_lt, rescaled_valid_eventually and no_factor_on_open_marked_chart: exact open-chart endpoint with the valid perturbation path and coordinate equality proved.

The source was registered via the same three build/index modifications that lean-add performs. No existing check, ledger, or workflow was changed. No proof placeholder or new foundational assumption was inserted. The first build exposed an argument-side mismatch for subtraction cancellation; the source is corrected and the new revision must be kernel-compiled and axiom-audited before review. The local environment cannot resolve GitHub for a git clone and has no Lean executable. Existing repository CI performs the checks. See the [PR checks](https://github.com/dovvnloading/loops-research-archive/pull/288/checks).

## Dependencies

H4_RIGIDITY is open, and H3_COERCIVITY, its prerequisite, is open. Neither is used as a theorem. No open ledger obligation is assumed. Lean uses Mathlib arithmetic and the existing QuadraticEscape.orbit recurrence (not its potential estimates). The written geometric identification uses the local square-root branch at a nonzero complex number and finite-mark configuration charts.

The exact target is H4_RIGIDITY and [master_transition.md, M7 Parameter rigidity](../../research/mlc_unified/master_transition.md#m7-parameter-rigidity), which permits replacement rigidity arguments. This is an obstruction to a specific proposed replacement, not a counterexample to the ledger statement.

## Boundary

H4_RIGIDITY, H3_COERCIVITY, MBTT, H1_MARKED_CONSTRUCTION, and MLC all remain open. The obstruction is specific to the usual normalization, the literal forgetful map deleting odd postcritical markings, and the twice-iterated full pullback. It does not exclude renormalizing the *restriction* of the second iterate to a quadratic-like domain, using additional marking data, or using another pullback construction. No assertion about existence of a nontrivial Mandelbrot fiber is made. The full Teichmüller-space construction and local chart identification are written mathematics; the exact finite cover-equation result, actual center normalization, rescaling contradiction, and open-neighborhood nonfactorization are Lean statements. No ledger status change is proposed.

## Attribution

Classical background is credited to Thurston and Douady–Hubbard; the relevant moduli formulation to Koch and Buff–Epstein–Koch–Pilgrim, spectral analysis to Buff–Epstein–Koch, and rank analysis to Filom (citations above). The exact all-branch recovery calculation was developed for this packet with ChatGPT GPT-6.2. No human mathematical review has been performed and no claim of universal priority is made.
