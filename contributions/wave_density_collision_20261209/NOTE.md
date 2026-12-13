---
ledger: KKL_WAVE_PUSHFORWARD_UNIFORM_PACKET_CONSTANT
result: partial
ai: OpenAI ChatGPT GPT-6.2 (original argument), OpenAI Codex GPT-6 (validation)
human_review: none
---

<a id="wave-density-collision-20261209"></a>

# Extremal-density collision bounds on actual finite conformal covers

Ledger statement being addressed:

> Construct a valid coefficient-one Wave pushforward theorem for the actual proof-used stationary source class. Either prove that every such source is one coherent single-crest or single-WAD-coordinate packet to which a complete DL-style logarithmic pruning proof applies, or replace coefficient one by a multiplicity-aware estimate with all repeated source conductance coordinates charged. The theorem must define boundary degree and document constants independent of period, horizon, access count, selector history, and leaf.

## Claim

For any finite unbranched conformal covering \(p:X\to Y\) of degree \(d\) between Riemann surfaces, and any parametrized locally rectifiable source path family \(\Gamma\) of finite positive conformal width \(w\), let \(\rho\) be the unique minimum-norm element of the \(L^2\)-closure of its admissible densities. Push this density sheet by sheet to the target, writing \(a_1(y),\ldots,a_d(y)\) for the nonnegative density values in target metric units. Define
\[
 C=\int_Y\left[(\textstyle\sum_i a_i)^2-\sum_i a_i^2\right]\,dA,\qquad
 R=\int_Y\left[\sum_i a_i^2-\max_i a_i^2\right]\,dA .
\]
Then, for the ordinary set of parametrized pushed paths, without a multiplicity weight on that family,
\[
 \boxed{\quad \frac{w^2}{w+C}\ \le\ \mathcal W(p_*\Gamma)\ \le\ w-R.\quad} \tag{1}
\]
In particular the deficit is at most \(wC/(w+C)\le C\) and at least \(R\). Equality of source and target width holds exactly when the source extremal density has at most one positive sheet over almost every target point. The opposite extreme, target width \(w/d\), holds exactly when all pushed sheet densities agree almost everywhere. The estimate applies to genuine annular covering stages independently of local connectivity; it does not assume their pushed path set is a single admissible marked Wave. A further conditional consequence below replaces the stationary paired-response coefficient by an explicit effective-degree sum.

## Evidence

### 1. Scope and conventions

Use the conformal width convention of the archive's [extremal Wave QA, Section 4](../../research/mlc_unified/qa_extremal_wave_2026-07-26.md): the 2-modulus/infimum of area of nonnegative metrics with every prescribed path having length at least one. Choose any smooth conformal background metrics on \(X,Y\) and use their length and area elements. Integrals along locally rectifiable paths are taken with their parametrizations, including repeated traversals if present. Ideal endpoints need not belong to the surface; use the full nonnegative line integral in the interior. The family \(p_*\Gamma\) is the set of compositions \(p\circ\gamma\), not a multiset. The images are locally rectifiable because \(p\) is smooth and locally conformal; no assumption about globally finite background length is needed. If the actual output definition requires simple paths or admissible marked leaves, that is a separate condition.

Write \(J(x)>0\) for the conformal *length* factor of \(p\), so its area Jacobian is \(J(x)^2\). A target density \(\eta\) pulls back to \(P\eta(x)=J(x)\eta(p(x))\). A source density \(u\) pushes sheetwise to \(u(x)/J(x)\) for \(x\in p^{-1}(y)\). Even if a global sheet numbering is not available, the sum, sum of squares, maximum and pairwise sum are well-defined Borel symmetric functions: use a countable evenly covered open atlas, with a Borel partition subordinate to it, to enumerate the finite fibers. For densities defined up to area-null sets the resulting functions are defined up to area-null sets, since each local inverse is a smooth conformal diffeomorphism. The change of variables on that partition gives
\[
 \int_Y\sum_{p(x)=y}\frac{u(x)^2}{J(x)^2}\,dA_Y(y)
 =\int_X u(x)^2\,dA_X(x). \tag{2}
\]
These formulas use length factors, not an unnormalized angular measure. Changing either background metric rescales each sheet density by the corresponding target length factor; the displayed energy integrals are unchanged.

Here \(d=\#p^{-1}(y)\) is the full covering degree. In a proper orientation-preserving annular covering extending to the prime-end circles, this is also the degree on the whole corresponding boundary circle. For the standard degree-two annular steps, \(d=2\), and for a composite of \(h\) such steps, \(d=2^h\). This does not identify \(d\) with a degree on a short ending multi-interval; no such substitution is needed. In particular, a local ending degree alone cannot be used to bound \(C\).

### 2. Minimum-norm density without assuming existence of an admissible extremal representative

Let \(K_\Gamma\subset L^2(X,dA_X;\mathbb R)\) be the norm closure of the classes having a Borel nonnegative representative \(u\) with \(\int_\gamma u\,ds\ge 1\) for every \(\gamma\in\Gamma\). The set before closure is convex, including for curves on which representatives matter: combine the particular admissible Borel representatives. The closure is nonempty because the width is finite, is convex and closed, and is contained in the nonnegative cone. The squared infimum of its norm is \(w\). We do **not** assert every representative of an \(L^2\) class is admissible, or that the minimum in the closure is itself admissible on every path.

For completeness, choose a sequence of admissible classes \(u_n\) with squared norms tending to \(w\). The midpoint lies in \(K_\Gamma\). The parallelogram identity gives
\[
 \|u_n-u_m\|_2^2
 =2\|u_n\|_2^2+2\|u_m\|_2^2-4\|(u_n+u_m)/2\|_2^2
 \le 2\|u_n\|_2^2+2\|u_m\|_2^2-4w.
\]
Thus \(u_n\) is Cauchy, with limit \(\rho\in K_\Gamma\) and \(\|\rho\|^2=w\). The same midpoint identity gives uniqueness. Select a nonnegative Borel representative of \(\rho\) (e.g. the a.e. limit of a subsequence of admissible representatives, set to zero off its convergence set). For every \(v\in K_\Gamma\) the segment \(\rho+t(v-\rho)\), \(0\le t\le1\), lies in \(K_\Gamma\). Expanding its squared norm and taking the right derivative at zero proves
\[
 \langle\rho,v\rangle\ge \|\rho\|_2^2=w. \tag{3}
\]
Only completeness and elementary Hilbert space algebra are used.

### 3. Lower estimate: all multiplicities in one energy

Put \(a_i(y)=\rho(x_i)/J(x_i)\) over the fiber \(p^{-1}(y)\). By (2), \(\int\sum a_i^2=w\). Write \(A(y)=\sum_i a_i(y)\). Pointwise Cauchy--Schwarz shows
\[
 w\le\|A\|_2^2=w+C\le dw,\qquad
 C=2\sum_{i<j}\int a_i a_j\ge0. \tag{4}
\]
The last sum may be formed using any measurable fiber enumeration; its total is intrinsic. In particular the charge includes *every* pair of positive source densities that occupies the same target point, not just literally identical projected curves or WAD labels.

For every admissible finite-area target density \(\eta\) for \(p_*\Gamma\), the conformal length change of variables along each parametrized curve gives
\(\int_\gamma P\eta\,ds_X=\int_{p\circ\gamma}\eta\,ds_Y\ge1\).
Also \(\|P\eta\|_2^2=d\|\eta\|_2^2<\infty\). Thus \(P\eta\) belongs to \(K_\Gamma\). Applying (3) and (2)'s change of variables in bilinear form,
\[
 w\le\langle\rho,P\eta\rangle
 =\int_Y A(y)\eta(y)\,dA_Y(y)
 \le\sqrt{w+C}\ \|\eta\|_2.
\]
Squaring and infimizing proves the lower bound in (1). If there are no finite-area admissible target densities the inequality is vacuous, but the next step supplies them.

### 4. Upper estimate: max-push of an actual admissible sequence

For each actual Borel admissible \(u_n\) as in Section 2, define
\[
 b_n(y)=\max_{x\in p^{-1}(y)}u_n(x)/J(x).
\]
It is Borel and \(P b_n\ge u_n\) pointwise. Therefore \(b_n\) is admissible on every \(p\circ\gamma\), even when different source paths give the same target path. Its energy is at most \(\|u_n\|_2^2\) by (2).

Let \(b(y)=\max_i a_i(y)\). The elementary estimate
\[
 |\max_i r_i-\max_i s_i|^2\le\sum_i |r_i-s_i|^2
\]
combined with (2) implies \(\|b_n-b\|_{L^2(Y)}\le\|u_n-\rho\|_{L^2(X)}\to0\). Hence
\[
 \mathcal W(p_*\Gamma)\le\lim_n\|b_n\|_2^2
 =\|b\|_2^2=w-R.
\]
This limiting argument deliberately does not use \(b\) itself as an everywhere-admissible density. This completes (1), including its application to a family whose minimum-norm class is only a limit of admissible representatives.

Subtracting (1) from \(w\) gives
\[
 R\ \le\ w-\mathcal W(p_*\Gamma)\
 \le\frac{wC}{w+C}\le C. \tag{5}
\]
The constants are exactly one, independent of period, horizon, marking cardinality, sheet count, selection history, or leaf. The *charge* \(C\) is not asserted to have a uniform bound.

### 5. Exact criteria for the two extremal degrees

Since all \(a_i\) are nonnegative, \(C=0\) if and only if at most one \(a_i(y)\) is positive a.e.; the same condition is equivalent to \(R=0\). If the target width equals \(w\), the upper bound forces \(R=0\). Conversely \(C=R=0\) in (1) forces equality. Thus an a.e. deck-disjoint extremal-density support is necessary as well as sufficient for exact coefficient-one preservation. This condition refers to area/energy, not to disjoint endpoint sets.

The lower bound \(w/d\) follows from (4), and the upper bound is \(w\). If the target width is \(w/d\), (1) forces \(C=(d-1)w\). Equality in pointwise Cauchy--Schwarz a.e. implies \(a_1=\cdots=a_d\) a.e. (the nonnegative integrand \(d\sum a_i^2-(\sum a_i)^2\) has integral zero). Conversely if the densities are equal, \(\int\max a_i^2=w/d\), and (1) gives equality. Both criteria remain true for \(d=1\). When \(w=0\), the max-push argument gives target width zero; ratio statements are then not used.

An equivalent exact accounting for the broad pushforward is available without requiring a regular deck group. Let \(\Gamma^{\mathrm{sat}}\) consist of every lift to \(X\) of every parametrized path in \(p_*\Gamma\). Lifts exist after choosing one preimage of an interior time; the interval domain gives unique continuation in both directions. For every admissible density on \(\Gamma^{\mathrm{sat}}\), the average of its \(d\) pushed sheet densities is admissible on every target path (sum the length tests over all \(d\) lifts); its area is at most \(1/d\) of the source area by Cauchy--Schwarz and (2). Pulling back target metrics gives the opposite inequality. Consequently
\[
 \mathcal W(\Gamma^{\mathrm{sat}})=d\,\mathcal W(p_*\Gamma). \tag{6}
\]
For a cyclic annular cover this saturation is exactly the union of deck translates of the source family. No multiplicity on the *target* family is introduced. Identity (6) alone gives the usual degree estimate; (1) adds a quantitative intermediate invariant and two equality criteria.

### 6. Sharpness: the archive's translated-rectangle obstruction

Take an actual degree-\(d\) cyclic annulus cover and a simply connected open quadrilateral \(Q\) in a single target collar chart, with a canonical crossing foliation of width \(v>0\). Let \(\Gamma\) be the union of its lifts in precisely \(m\) distinct sheets, \(1\le m\le d\), with identical target foliation and all path length tests within the open rectangles. The rectangles are disjoint. The minimum-norm density is the canonical rectangular density in each chosen sheet and zero outside: in rectangle coordinates \((0,L)\times(0,H)\), for horizontal leaves, density \(1/L\) is admissible and minimizes area \(H/L=v\) by one-dimensional Cauchy--Schwarz on each horizontal line followed by Fubini. Extend by zero; conformal invariance and disjointness give \(w=mv\).

The pushed densities are \(m\) copies of the same density on \(Q\) and \(d-m\) zero densities. Thus
\[
 C=m(m-1)v=(m-1)w,\qquad R=(m-1)v.
\]
Both sides of (1) equal \(v\), the actual target width. This includes the archived counterexample for \(m=d=2\), and works for intermediate multiplicities \(m<d\), where using the entire degree alone can be strictly weaker. Adding the archive's zero-width outer leaf does not change the admissible closure minimum: by subadditivity the width is unchanged, and inclusion plus uniqueness of the closed-convex minimizer gives the same extremal class. Thus even making the Wave's base connected does not eliminate this energy charge.

### 7. Consequence for the paired stationary Series inequality

This is a conditional application to the actual stage covers in the archive's [uniform-survivor closure audit, Proposition 4.1](../../research/mlc_unified/kkl_stationary_bl0_uniform_response_closure_audit.md#proposition-41-packet-local-response-only), not a proof of the missing paired realization. Suppose an actual stationary packet of width \(s>0\) has two exact source occurrence families \(B_-,B_+\) of finite widths \(w_-,w_+>0\) satisfying
\[
 s\le (w_-^{-1}+w_+^{-1})^{-1}.
\]
Suppose the two *entire pushed families* are Waves or are contained in certified admissible output Waves \(D_-,D_+\). In each branch compute (4) using its own actual covering and its source occurrence family's unique extremal-density class; define the effective degree
\[
 e_\pm=1+C_\pm/w_\pm \in[1,d_\pm].
\]
By (1) and monotonicity, \(M=\max(\mathcal W(D_-),\mathcal W(D_+))\) satisfies \(M\ge w_\pm/e_\pm\). The Series hypothesis then yields
\[
 \boxed{\quad M\ge s(1/e_-+1/e_+).\quad} \tag{7}
\]
Indeed \(1/s\ge1/w_-+1/w_+\ge(1/e_-+1/e_+)/M\). This improves the coarse reciprocal-degree surplus whenever a branch has a smaller effective than full degree. It makes no addition of widths of overlapping output families.

For two degree-two covers, at each target define the asymmetry energy \(D_\pm=\int (a_1-a_2)^2=w_\pm-C_\pm\). Then \(e_\pm=2-D_\pm/w_\pm\). In particular:
* If either \(D_\pm>0\), (7) supplies a strict packet-local gain over \(s\).
* If one branch satisfies \(D_\pm\ge\epsilon w_\pm\) for some fixed \(0<\epsilon\le1\), the gain is uniform:
\[
 M\ge \left(\frac12+\frac1{2-\epsilon}\right)s
 =\left(1+\frac{\epsilon}{2(2-\epsilon)}\right)s .
\]
The other branch needs only its full degree-two bound.
* If instead \(C_\pm\le E\) in both branches, then (5) gives \(w_\pm\le M+E\), so \(M\ge2s-E\), recovering the coefficient-one additive response without assuming a common crest. More generally if the retained output is a Wave only after deleting a subfamily of target width at most \(L_\pm\), subadditivity shows that the remaining output has width at least \(w_\pm^2/(w_\pm+C_\pm)-L_\pm\); the deletion is an additional explicit charge, not part of \(C_\pm\).

A bounded end degree, two distinct occurrences, or noncollision of individual endpoint pairs does not establish \(D_\pm\ge\epsilon w_\pm\). Conversely exact coefficient-one transfer does not require a single geometric rectangle, provided its extremal density is sheet-disjoint a.e. Equations (5) and (7) give specific analytic tests that can be attacked in the actual stationary construction. To iterate (7), effective degrees must be calculated for the relevant retained occurrence families at each actual stage, not assigned from an abstract interval itinerary.

### 7.1 Follow-up: extract a single marked Wave by pooling the exact occurrences

The companion [JOINT_WAVE_EXTRACTION.md](JOINT_WAVE_EXTRACTION.md) proves a stronger geometric result for actual finite annular covers, with no common-crest assumption. Normalize the target circumference to one. For a Borel family of genuine simple inner-to-inner marked source paths of width \(w\), each ending in a single connected source interval \(J\) of angular length at most an integer \(k\), and every \(0<r<1/4\), it constructs an actual marked target Wave on one injective covering chart of width at least
\[
 \frac{(1-2r)w-k/r-2}{\min(d,k+1)}.
\]
A local excursion metric costs at most \(k/r+2\), the minimizing-density sliding-cut average costs at most \(2rw\), and at most \(k+1\) lifted open strips meet the whole connected \(J\). The marking is preserved by homotopy lifting. In particular this is a genuine Wave extraction, not a bound for an intersecting pushforward.

For the two exact disjoint occurrence families on the same source annulus in Definition 4.1 of the survivor analysis, the disjoint untrimmed immersion images force disjoint source interior supports, so their joint width is \(w_-+w_+\ge4s\) by exact Parallel and Series. If both end in the same connected interval \(J\) of whole-interval angular degree at most two, choosing \(r=1/32\) yields one actual target Wave \(D\) with
\[
 \boxed{\mathcal W(D)\ge\tfrac54 s-22.}
\]
This holds even when each branch separately suffers maximal degree-two collision; it does not invoke the false coefficient-one Wave lemma. The full proof, Borel and marking checks, and precise native common-ending-interval predicate \(\mathsf{CE}_2(h)\) are in the companion note. The common interval/degree predicate, the native paired realization and uniform output controllability (unless a bounded endpoint bank is supplied) are not discharged by this theorem. The finite-stage physical continuum degree alone does not certify the whole prime-end interval degree. No ambient assembly or MLC claim follows.

### 8. Verification and adversarial checks

The proof is a written argument; the only analytic tools are smooth conformal change of variables, line-integral invariance under local conformal changes of coordinates, completeness of \(L^2\), and Cauchy--Schwarz/Fubini. The minimum-norm argument was included explicitly to avoid importing a theorem about existence of an everywhere-admissible extremal metric. In particular:
- all assertions about the image curve family use parametrized curves, not the erased geometric trace of a possibly self-overlapping path;
- no pointwise admissibility is claimed for an a.e. equivalence class;
- no full pullback equality is imposed on the original family;
- the full degree is used only as a crude bound; \(C\) is conformal energy, not angular mass;
- for exactly repeated rectangles the loss is linear in repeated width, so the old false universal logarithmic claim is not recovered;
- the stationary gain is conditional on the exact Series hypothesis and actual admissible Wave containment; a pushforward with crossing paths does not magically become a Wave.

### 9. Lean verification of the variational step

[WaveCollisionEnergy.lean](../../formalization/weighted/WaveCollisionEnergy.lean)
takes the admissible classes as sets in real inner product spaces. The source
space is complete. The source set must be nonempty and convex and its
width positive. The file defines width as the infimum of squared norms.

* `width_le_on_closure` extends the lower bound to the closure by continuity.
* `extremal_support` applies Mathlib's Hilbert projection theorem to the
  closure and proves (3), including the equality between minimum energy in
  the closure and the infimum over the original classes.
* `collision_bounds` requires a pullback `P` taking admissible target
  classes to admissible source classes, a continuous max-push `B` in the
  other direction, and the pairing identity with the sheet sum `A`.
  It proves positivity of the denominator and both bounds in (1), written
  with the squared norms of the sum and maximum. In the notation of
  Sections 3 and 4 these are `w + C` and `w - R`. The upper bound uses
  membership in the target closure. No everywhere-admissible minimizer
  is required.
* `collision_deficit` proves (5) from these bounds and nonnegativity of
  the collision term.

The geometric interpretations of these maps, the change of variables,
the sheet identities and the almost-everywhere equality criteria use the
written arguments above. The joint annular extraction is also a written
argument. The Lean result leaves the stationary uniformity question open.

[The exact endpoint check](check_collision_endpoints.py) uses two target
cells with one, two or three sheets and all loads in {0, 1, 2}. For every
nonzero array it compares two different admissible sets with the same
source energy. A strict half-space realizes the lower infimum and strict
coordinate bounds realize the upper one. Their minimizing vectors are
excluded from the admissible sets. The all-zero arrays are handled
separately, before any division. These are finite examples.

From the repository root run `python -B contributions/wave_density_collision_20261209/check_collision_endpoints.py`.
From `formalization/weighted/` run `lake build WaveCollisionEnergy`.
The weighted workflow checks the full package and audits its declarations.

## Dependencies

Ledger context: DL23_ANNULAR_WAVE_BUFFER_EXTRACTION; KKL_BROAD_WAVE_PUSHFORWARD_COUNTEREXAMPLE. For the application in Section 7 only: KKL_STATIONARY_EXACT_OCCURRENCE_SERIES_CONDUCTANCE and the open typed paired-Wave realization as an explicitly conditional hypothesis. No unproved source lemma A.13 is used. For the marked path convention, see Kahn--Kapiamba--Lyubich, [arXiv:2606.27272v1](https://arxiv.org/html/2606.27272v1), Appendix A.1 and A.3; the broad pushforward claim in Lemma A.13 is not invoked. The proof uses only elementary Hilbert-space and conformal modulus tools as explained above.

## Boundary

Keep KKL_WAVE_PUSHFORWARD_UNIFORM_PACKET_CONSTANT open. This proves a uniform **multiplicity-sensitive inequality for actual conformal covers**, not a uniform bound on its new collision charge for the proof-used native stationary class. In particular, (1) is about the whole pushed curve family; it is not a theorem extracting a single genuine marked Wave from arbitrary projected curves. The effective-degree threshold (7) requires the stated native Series and Wave output predicates and a uniform asymmetry estimate for strict uniform gain. Neither is established here. Ambient assembly, omission charges, output controllability, absolute scale, and the finite-horizon stationary reconstruction remain separate. No MLC, H1--H4, or stationary survivor closure is claimed. The analytic inequality and the sharp equality criteria are proposed for independent mathematical review, not claimed to be a worldwide first.

## Attribution

Builds on the archive's [extremal Wave QA, Sections 7 and 12](../../research/mlc_unified/qa_extremal_wave_2026-07-26.md), [uniform-constant source audit](../../research/mlc_unified/kkl_wave_uniform_constant_source_audit.md), [stationary uniform-survivor closure audit](../../research/mlc_unified/kkl_stationary_bl0_uniform_response_closure_audit.md), [two-component deck-collision formula](../../research/independent_audits/kkl_two_component_wave_deck_collision_20261106.md), [two-packet normal form](../../research/independent_audits/kkl_annular_wave_two_packet_normal_form_20261106.md), and [ambient shared-crest response](../../research/independent_audits/stationary_transport_attack_20261124/AMBIENT_SHARED_CREST_RESPONSE.md). The prior audits identify angular collision, repeated WAD coordinates and the need for multiplicity-aware transfer; this contribution supplies an analytic collision energy of the source minimum-norm density, including the case where an admissible minimizer is not known to exist. The proof is independent of a single-crest assumption. Repository code search for occupation density, Cauchy--Schwarz pushforward and multiplicity-aware terms did not identify this two-sided extremal-density inequality; that search is not a literature-priority assertion.
