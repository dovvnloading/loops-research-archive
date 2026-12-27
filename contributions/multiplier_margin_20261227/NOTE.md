---
ledger: H4_RIGIDITY
result: partial
ai: Claude (Anthropic), through Claude Code; it wrote the Lean proof and this note
human_review: none
---

<a id="multiplier-margin-20261227"></a>

# Satellite copies shrink when their ratios grow like a power of the period

Ledger statement being addressed:

> Controlled marked towers yield connected relative parameter neighborhoods forming a basis at the parameter with diameters tending to zero, either directly or through a precisely applicable trivial-fiber theorem.

## Claim

Nothing is assumed in this packet.

Follow a cycle of exact period \(P\) of \(f_c(z)=z^2+c\) as \(c\) moves, and let \(\lambda(c)\) be its multiplier.

**Theorem 1.** For every \(\delta>0\) there are \(\kappa>0\) and \(e\) such that, for all \(P\ge1\) and all such cycles,

\[
1<|\lambda(c)|<1+\kappa P^{-e},\quad |\lambda(c)-1|\ge\delta\quad\Longrightarrow\quad\lambda'(c)\ne0 .
\]

**Theorem 2.** For every \(\delta>0\) there are \(C\) and \(e\) such that the following holds. Let \(c\in\mathcal M\), and suppose that for arbitrarily large \(P\) there is a repelling cycle of exact period \(P\) that is attached to a root of unity \(\omega\) of order at least \(CP^e\) with \(|\omega-1|\ge\delta\). Then \(c\) has a decreasing basis of connected relative neighborhoods in \(\mathcal M\) whose diameters tend to zero.

"Attached" is meant as in `component_edges_20261227`. In classical terms \(c\) lies in infinitely many satellite copies, where the ratio of periods is at least a fixed power of the period before, and the angle of attachment stays away from zero.

How this serves the row: `fast_satellites_20261227` needs a ratio that grows much faster than exponentially in \(P\). `uniform_multiplier_chart_20261227` has a linear condition, but assumes the estimate (M), which is Theorem 1 with a margin that does not depend on \(P\). Theorem 1 proves a weaker form of (M), and that is enough for ratios that grow like a power of \(P\).

## Evidence

The theorems are `marginAt_power` in [MultiplierMargin.lean](../../formalization/weighted/MultiplierMargin.lean) and `shrinking_connected_nhds_of_powerSatellite` in [PowerSatellites.lean](../../formalization/weighted/PowerSatellites.lean).

**The differential.** Let \(b_0,\dots,b_{P-1}\) be the cycle and suppose \(\lambda'(c)=0\). By `multiplier_transversality_20261227` there are \(a_i\) with \(\sum a_i=0\) such that

\[
Q(z)=\sum_i\frac{1}{(z-b_i)^2}+\frac{a_i}{z-b_i}
\]

satisfies \(f_*(Q\,dz^2)=Q\,dz^2\), and one step of \(f\) loses at most \(L=4\pi\log|\lambda|\) of the mass \(\int|Q|\). We show \(L\ge\kappa P^{-e}\).

**1. Ratios** (`ratio_near_const`, `Marks.ratio_chain`). Let \(J_n\) be a branch of \(f^{-n}\) on a disc \(D\), \(n\le P\), and \(Q_n=(J_n')^2\,Q\circ J_n\). Triangle inequalities along the chain give
\(\int_D\bigl(|Q_n|+|Q-Q_n|-|Q|\bigr)\le nL\).
So if \(|Q|\ge\mu\) on \(D\), the holomorphic function \(\theta=Q_n/Q\) is close to the segment \([0,1]\) in the mean. The function \(|\theta|+|1-\theta|-1\) is subharmonic, hence \(\theta\) is close to a constant on a smaller disc. If \(J_n\) maps a point of the cycle to the cycle, then \(\theta=1\) there, because the double poles have coefficient one. If it maps a point of the cycle to a point off the cycle, then \(\theta=0\) there.

**2. Scale** (`Good`, `rad`, `loss_ge`). Take the largest \(s\) such that around every \(b_i\), on a disc whose radius is \(s\) times the derivative along the cycle, all branches of \(f^{-n}\), \(n\le P\), that follow the cycle exist and there is no other point of the cycle. Choose the base point \(u\) of the cycle where this radius is smallest, and use \(x=(z-u)/s\) as coordinate. Then the points of the cycle are at distance at least one from each other. A weak form of Koebe's theorem (`weak_koebe`) bounds the \(a_i\) by a constant that depends on \(\delta\) only.

**3. Lower bounds for \(Q\)** (`lower_diff`). In a disc of fixed radius, \(Q\) is the sum of the terms from the few near points of the cycle, an affine function, and a bounded remainder. By Jensen's argument it has at most \(N\) zeros there, with \(N\) independent of \(P\), and outside discs of radius \(r\) around these zeros and the near points it is at least a constant times \(r^N\).

**4. Critical values** (`Marks.no_critical_value`). Extend \(J_n\) step by step to the disc of radius \(R-n/(2P)\). This can only fail if the critical value \(c\) equals \(J_n(x_*)\) for some \(x_*\) at distance at least \(1/(2P)\) from the boundary. Pass to the double cover \(x=x_*+t^2\). There \(J_{n+1}\) is a single odd function of \(t\). Over \(x=0\) it takes the values \(b\) and \(-b\), where \(b\) is a point of the cycle and \(-b\) is not. So the ratio \(\theta\) is one at one of these points and zero at the other. There is a path between them that goes once around \(t=0\) and keeps a distance of a power of \(1/P\) from all bad points. Along it \(\theta\) is almost constant if \(L\) is less than a small power of \(1/P\). This is a contradiction.

**5. No other point of the cycle is close** (`Marks.mark_to_mark`, `Marks.far_marks`). By 4 the return branch \(I=J_P\) exists on a disc of large radius \(R\) in the coordinate \(x\). If another point \(y\) of the cycle had \(|y|\le200\), then by 1 the branch \(I\) would map it to the cycle, so \(I(y)=y\). But \(|I(y)-y/\lambda|\le\mathrm{const}\cdot|y|^2/R\), so \(|\lambda-1|\ge\delta\) is violated when \(R\) is large.

**6. End** (`double_chain`, `Marks.good_of_chain`). By 4, 5 and the weak Koebe theorem, all the radii in 2 could be doubled. This contradicts the choice of \(s\).

**From Theorem 1 to Theorem 2** (`nearly_constant_uniform`, `shrink_of_marginAt`). This is the argument of `uniform_multiplier_chart_20261227`. The step from small area to small diameter has bounds that do not depend on the radius of the disc of multipliers. So this radius may depend on \(P\), and a satellite step of ratio \(CP^e\) is still inside the disc.

To compile it: `(cd formalization/weighted && lake build PowerSatellites)`. The Lean workflow on the pull request also checks the axioms.

## Dependencies

No ledger row and no hypothesis. From this archive: `MultiplierTransversality`, `UniformMultiplierChart` (only its unconditional parts), `ComponentEdges`, `FastSatellites`, `AttractingParameters` and `QuadraticPeriodicMotion`.

## Boundary

- The numbers \(C\) and \(e\) exist but are not computed. They depend on \(\delta\).
- Not covered: satellite steps whose ratios are unbounded but grow slower than this power of the period, steps whose angles tend to zero, bounded ratios, and primitive copies. Each needs its own estimate.
- The estimate (M), with a margin that does not depend on the period, is not proved here.
- This packet does not construct a parameter with such steps. `H4_RIGIDITY` and MLC stay open.

## Attribution

Uniform charts for the multiplier near the unit circle, by means of the invariant quadratic differential, are due to Manvir Jaswal, *Nearly neutral cycles of unicritical polynomials* (2026 preprint). The proof above, with a margin that is a power of the period, was written for this archive, and no other formalization was used.
