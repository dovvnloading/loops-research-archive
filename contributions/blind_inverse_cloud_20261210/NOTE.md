---
ledger: H4_RIGIDITY
result: partial
ai: OpenAI GPT-6.2 (mathematical construction, proof drafting, adversarial checks)
human_review: none
---

<a id="blind-inverse-cloud-20261210"></a>

# Blind inverse clouds: a sharp three-generation parameter fingerprint

## Claim

For the actual family \(f_c(z)=z^2+c\) over the complex plane, the complete balanced depth-\(n\) inverse cloud of any unknown seed, observed in an unknown nondegenerate similarity chart, determines \(c\) for \(n\ge3\) (up to conjugation if orientation is unknown). Two real, magnitude-only readings suffice for the unoriented version. This threshold is sharp: at depth two every pair of nonzero parameters admits exactly similar clouds after a seed change. A division-free, quantitative two-observable comparison gives a uniform Lipschitz parameter estimate under bounded, noncollapsing chart scales, including at \(c=0\).

The further results exhibit an exact real-affine alias, remove it under a common chart and radial contrast, and quantify the effect of mean nonlinear fitting error. All statements concern finite global inverse populations; this is a conditional H4 interface, not a proof of H4 or MLC.

## Evidence

### 1. The actual balanced inverse distribution

For every \(c,w\in\mathbb C\), choose either root \(r_c(w)\) of \(r^2=w-c\). Recursively define
\[
A_0(c,w;g)=g(w),\quad
A_{n+1}(c,w;g)=\tfrac12\{A_n(c,r_c(w);g)+A_n(c,-r_c(w);g)\}.
\]
The two signs enumerate every inverse including multiplicity at zero. Any square root differs from the chosen one by sign, so the average is independent of the choice. This is the empirical integral over the \(2^n\) roots of \(f_c^{\circ n}(z)-w\), counted with multiplicity; no assumptions on the Julia set or on the seed are needed.

For \(M_k=A_n(c,w;z\mapsto z^k)\), direct averaging over a pair \(\pm r\) gives odd moments zero and even one-step moments \((w-c)^j\) at order \(2j\). In particular at depth two,
\[
M_2=-c,\quad M_4=w-c+c^2,\quad M_6=-3c(w-c)-c^3.
\]
Applying one further balanced inverse step cancels the seed terms. Induction on all subsequent depths therefore yields
\[
(M_1,M_2,M_4,M_6)=(0,-c,c^2-c,3c^2-c^3)\qquad(n\ge3).
\]
Under \(z\mapsto az+b\), the centroid becomes \(b\); the centered moment \(m_k\) becomes \(a^kM_k\). These are *observables* of the unlabeled observed cloud, not attached genealogical labels.

Lean: root_sq, average_one_eq_pair, average_affine, mean_succ, second_at_two, two_fourth, fourth_at_three, two_sixth, sixth_at_three, centroid, centered_scale, observed_moments.

### 2. Sharp blindness at depth two

Let \(c,d\ne0\), choose \(a^2=d/c\), and put \(w'=a^4(w-c)+d\). The polynomial identity
\[
f_d^{\circ2}(az)-w'=a^4(f_c^{\circ2}(z)-w)
\]
implies identical root multisets under the similarity \(z\mapsto az\), including ramification multiplicities. More strongly, Lean proves equality of empirical integrals for every test function, using the two-sign inverse construction rather than just a polynomial comparison. The result is sharp between depths two and three; it is not an assertion about all possible observation protocols at smaller depths.

Lean: one_step_similarity, two_step_similarity, two_step_any_nonzero_parameters. The depth-two seed freedom is essential: this is not a negative theorem for a prescribed known seed.

### 3. Three-generation reconstruction, with and without phase

At \(n\ge3\), write \(P=m_2=-a^2c\) and \(T=m_2^2-m_4=a^4c\).
For \(a\ne0\), \(P=0\) exactly when \(c=0\). Otherwise \(c=P^2/T\). Lean's totalized division returns zero also at \(c=0\). No scale or translation is required to compute this ratio. The fourth moment is the first seed-free even moment beyond order two.

If even the relative complex phase of the moments is lost, use the intensities
\[
I_4=|m_4/m_2^2|^2,\qquad I_6=|m_6/m_2^3|^2.
\]
Use \((0,0)\) when \(m_2=0\). For \(c\ne0\), writing \(u=1/c=x+iy\), they become
\[
A=|1-u|^2=1-2x+x^2+y^2,\quad
B=|1-3u|^2=1-6x+9x^2+9y^2.
\]
Hence \(x=(B-9A+8)/12\) and \(|u|^2=(B-3A+2)/6\). Equality of the two intensities implies equality of \(x\) and \(y^2\), so the reciprocal parameters agree or are complex conjugates. The pair \((0,0)\) is impossible for nonzero parameters because it would simultaneously require \(u=1\) and \(u=1/3\). Conjugation leaves both readings invariant. These are genuine magnitude-only readings; in particular they do not require phase synchronization.

Lean: decode_scaled, decode_cloud, radial_expansion, radial_ne_zero, radial_eq_imp, radial_conj, intensity_scaled, intensity_cloud, parameter_eq_or_conj, parameterIntensity_conj.

### 4. Cross-defect estimate: stability even at zero

Take two independent clouds for \(c,d\), with arbitrary seeds, translations and depths at least three, with complex chart scales \(a,b\). Set
\[
P=-a^2c,\quad Q=-b^2d,\quad T=a^4c,\quad S=b^4d.
\]
Thus \(P^2=cT,\ Q^2=dS\). Assume positive \(\kappa\) and nonnegative \(L\) satisfy \(\kappa\le |a|^4,|b|^4\) and \(|a|^2,|b|^2\le L\). Suppose
\[
|P-Q|\le\varepsilon,\qquad |T-S|\le\varepsilon.
\]
The exact identity
\[
(c-d)T=(P-Q)(P+Q)+d(S-T)
\]
implies
\[
\kappa |c-d||c|\le\varepsilon(|P|+|Q|+|d|).
\]
The symmetric identity gives the corresponding bound with \(c,d\) interchanged. Add both and use \(|P|\le L|c|\), \(|Q|\le L|d|\):
\[
\kappa|c-d|(|c|+|d|)\le\varepsilon(2L+1)(|c|+|d|).
\]
If both parameters vanish the conclusion is immediate; otherwise cancel their *sum of norms*, not either parameter or any moment:
\[
\boxed{\kappa|c-d|\le(2L+1)\varepsilon.}
\]
No bound on the parameters themselves is needed. The argument works at zero even though the naive quotient formula is singular there. This estimate controls errors in the centered second moment and quartic defect, not separately in a noisy fourth moment without further bounds.

Lean: defect_cloud, one_sided_cross_defect, cross_defect_lipschitz, cloud_lipschitz, eq_of_approxClouds. The scale lower bound is not cosmetic: when scales tend to zero, both observables vanish for every fixed parameter. The theorem does not assert scale-independent noise conditioning in that regime.

### 5. A conditional H4 replacement interface

For two actual parameters let ApproxClouds(c,d,κ,L) mean that for every positive error there exist complete balanced inverse clouds at possibly different depths at least three, possibly different seeds, and independent similarity charts satisfying exactly the common scale bounds and the two error bounds above. The quantitative theorem forces \(c=d\). This is an explicit comparison of observable data, not a postulated identity of parameters.

For any continuous monotone surjection \(q\) from the actual bounded-critical-orbit Mandelbrot locus onto a locally connected Hausdorff space, if the magnitude-only fingerprint is constant on a fiber, that fiber lies in \(\{c,\bar c\}\). Its connectedness makes it a singleton. The earlier compactness and monotone-quotient theorem then give connected relative open neighborhoods forming a basis at that parameter. Equivalently, the new sufficient comparison interface is: for each \(d\) in the fiber, either ApproxClouds(c,d,κ,L) or ApproxClouds(c,conj(d),κ,L) holds, with positive κ and finite L. The same conclusion follows. No tower or canonical quotient is asserted to satisfy this new premise.

The topological mechanism here is inherited, not a new proof of monotone-model existence. The proposed comparison deliberately discards branch ordering and permits changes of terminal seed. Its physical realization is the exact missing analytic interface.

Lean: singleton_fiber_of_intensity, connected_basis_of_intensity, connected_basis_of_approxClouds.

### 6. Reproducibility and audit

- `formalization/weighted/BlindInverseCloud.lean` contains the actual quadratic inverse-tree averaging proofs and the explicit conditional topological endpoint. Registered in the weighted Lake targets, physical bridge index, and source table (METADATA: no physical tower comparison established).
- `check_exact.py` uses standard-library Gaussian rational arithmetic and Newton identities on monic iterate polynomials, independent of the Lean tree recurrence. It tests repeated roots, zero, small complex parameters, complex scaling, arbitrary seeds and exact polynomial aliasing, plus the cross-defect identity and the squared stability inequality. Finite regression, not proof. The contribution-intake workflow passed on commit 23a80f2637556640c0e7fb4c876429fb3ba641fd. The exact regression enumerates 189 affine moment cases, 63 depth-two aliases and 441 stability cases (693 total; also reproduced locally).
- Lean was not installed in the authoring runtime. The first weighted-mathlib workflow failed on three elaboration errors in this module (mean_succ induction unfolding, intensity simplification, multiplication cancellation lemma name); the present revision repairs these. The repaired 36-theorem revision (1a864be52922e34566693065754d4728868c912c) passed the weighted-mathlib build and transitive-axiom audit, workflow run 48604928249. The pull request is deliberately a draft. Neither the finite check nor written argument certifies Lean elaboration.

### 7. Real-affine stress test: an exact Joukowski alias at every depth

The natural attempt to replace similarity charts by uniformly quasiconformal charts is false for the unrestricted seed protocol. Define \(J(z)=z+z^{-1}\) for \(z\ne0\). Direct algebra gives
\[
J(z^2)=J(z)^2-2,\qquad J(-z)=-J(z).
\]
Consequently the complete balanced inverse averages for \(c=0\) and \(d=-2\) intertwine under \(J\), at every depth \(n\) and every nonzero seed \(w\):
\[
A_n(-2,J(w);g)=A_n(0,w;g\circ J).
\]
Proof: for a root \(r\) of \(w\), \(J(r)\) is a square root of \(J(w)+2\), and \(J(-r)=-J(r)\). Apply the two-sign average lemma and induction, including multiplicities.

For \(R>1\), take \(w=R^{2^n}\). All leaves of the zero-parameter cloud have norm \(R\). On that circle \(J(z)=L_R(z)=z+R^{-2}\bar z\), a real-linear chart whose singular values are \(1+R^{-2}\) and \(1-R^{-2}\). Its distortion ratio is \((R^2+1)/(R^2-1)\); its point displacement on the cloud is exactly \(1/R\). This supplies a common chart for the two clouds at any specified depth, and even the same chart across all depths when seeds are allowed to vary with depth. Both parameters belong to the actual Mandelbrot set (critical orbits 0 and 0,-2,2,2,...). They are not conjugate. Thus even exact affine cloud equivalence is not sufficient without a conformality constraint or an additional calibration. For large \(R\) the distortion ratio approaches one and the displacement approaches zero, but **the cloud radius grows without bound**. This example does not contradict stability on a uniformly bounded observation region, nor does it establish failure for seeds restricted to the filled Julia sets.

Lean: joukowski_square, joukowski_neg, average_joukowski, squareHeight_pos, root_on_shell, average_on_shell, joukowski_on_shell, circleChart_displacement, circleChart_distortion, all_depth_affine_alias, alias_parameters_in_mandelbrot.

### 8. Radial-diversity theorem: statistical enforcement of conformality

The preceding alias works because there is only one radial population. Consider two complete balanced inverse clouds of \(f_c\), with arbitrary respective seeds and depths at least three, and write
\[
E_i=\mathbb E_i[z\bar z].
\]
Suppose one and the same nonconstant real-affine chart \(H(z)=az+b\bar z+t\) sends the two empirical measures to two complete balanced inverse clouds of \(f_d\), again with arbitrary seeds and depths at least three. Equality of empirical measures means equality of integrals against all complex test functions; no inverse genealogical correspondence is assumed.

The centroids of all four clouds vanish, hence \(t=0\). Expanding the centered second moments gives
\[
m_{2,i}(H)=-a^2c-b^2\bar c+2abE_i.
\]
Both transformed moments equal \(-d\); subtracting gives \(2ab(E_1-E_2)=0\). If \(E_1\ne E_2\), then \(ab=0\). Nonconstancy means one coefficient is nonzero, so the chart is conformal or anticonformal. The exact second/fourth decoder from §3 then gives \(d=c\) or \(d=\bar c\). This is a genuine extension beyond prescribed similarities: the chart type is a **conclusion**, obtained from two marginal populations and only a common frame. The same argument applies to any four measures having these moment identities.

For approximate second-moment agreement in the centered common chart, suppose each residual satisfies \(|m_{2,i}(H)+d|\le\varepsilon\). Subtracting and applying the triangle inequality yields
\[
|a||b||E_1-E_2|\le\varepsilon.
\]
If \(\max(|a|,|b|)\ge s>0\) and \(|E_1-E_2|\ge\Delta>0\), then
\[
\min(|a|,|b|)\le\varepsilon/(s\Delta).
\]
Thus two populations with uniform radial contrast suppress the minor coefficient even with imperfect moment matching. This bound controls anisotropy, not by itself the parameter error in an arbitrary nonlinear chart. Exact comparison of all four measures is stronger than needed for the exact theorem (first, second and fourth moments suffice); the quantitative anisotropy lemma needs only the two second moments.

For the zero-parameter cloud, \(E=R^2\) exactly for a prescribed leaf radius \(R\), verified using the shell lemma. The Joukowski alias cannot be realized by a single nonconstant real-affine chart for two different radii: \(0,-2\) are neither equal nor conjugate. This explains precisely how the additional population breaks the loophole.

Lean: average_add, average_scale, average_const, average_conj, radialEnergy_shell, realAffine_mean, realLinear_second, scaled_power_average, conj_scaled_power_average, eq_of_scaled_second_fourth, two_cloud_real_affine_rigidity, radial_contrast_anisotropy, radial_contrast_minor_coefficient.

### 9. New analytic interface and limitations

A candidate physical replacement for H4 now involves (i) two genuinely balanced inverse populations with distinct radial energies in the same actual global polynomial coordinate, (ii) one common observation chart, and (iii) sufficiently small moment defects. For a uniform bound proportional to the absolute fitting error, keep the contrast uniformly positive; §11 allows it to shrink if the fitting error is correspondingly smaller. The physical marked tower supplies none of these automatically. Separate charts fitted independently at different scales allow the alias; bounded dilatation alone is not a substitute. A complete three-generation local polynomial-like return is not automatically a full three-generation global quadratic inverse cloud. Those are separate construction and normalization obligations.

The new 24 declarations in the first affine extension reached CI with two elaboration failures (conjugation of the numeral 2, coercion in the circle inverse calculation); this revision repairs those. The repaired 60-declaration revision (57d9a87f27660b8a0f39127f5f44c8fb6011ae74) completed the Lean build successfully; and the complete transitive-axiom audit succeeded (weighted workflow 48607033912). The independent exact checker `check_joukowski_affine.py` passed locally: 48 all-depth Laurent aliases, 108 harmonic moment cases and 180 radial-contrast bounds (336 additional finite regressions). No global gate is promoted.

### 10. Uniform reference pair and statistical nonlinearity estimate

The radial gap need not be assumed to exist for arbitrary global quadratic inverse populations. For every parameter with \(|c|\le3\), the two fixed seeds \(0\) and \(200000\), both at depth exactly three, give leaf radii respectively at most 3 and between 4 and 6. Indeed, any child \(z\) of \(w\) satisfies \(|z|^2=|w-c|\). The upper-bound chains are \(3\to3\to3\to3\) and \(200000\to500\to23\to6\); the lower-bound chain for the latter is \(200000\to400\to19\to4\). Each arrow follows from \(|w|-3\le |z|^2\le |w|+3\). Thus both populations lie in the disk of radius 6, and their mean-square radii differ by at least \(16-9=7\). This applies to the entire Mandelbrot locus using the archive's radius-three bound. The second seed is external, not part of a guaranteed physical carrier.

For general source populations at depths at least three, let \(h\) be an arbitrary common observation map (with centered target readings) and \(L(z)=az+b\bar z\) a common real-linear fit. Let the source leaf radii be bounded by \(R\), the output norms \(|h(z)|\le B\), and \((|a|+|b|)R\le B\). Suppose each population has mean fit error \(\mathbb E|h-L|\le e\), not a maximum error. Assume the first and second \(h\)-populations have second harmonic moment \(-d\), and the first has fourth harmonic moment \(d^2-d\); these follow from exact transport of empirical measures to complete actual depth-three-or-deeper \(d\)-clouds, but require only three low-order observations. Assume \(0<s\le1\), \(1\le A\), \(\max(|a|,|b|)\ge s\), \(|a|,|b|\le A\), \(|c|,|d|\le C\), and radial contrast at least \(\Delta>0\).

The elementary factorization bounds on a disk of radius \(B\) are
\[
|x^2-y^2|\le2B|x-y|,\qquad |x^4-y^4|\le4B^3|x-y|.
\]
The balanced averages preserve order and satisfy the triangle inequality. Therefore the two second-moment residuals of \(L\) are bounded by \(2Be\). The radial contrast theorem gives \(\min(|a|,|b|)\le2Be/(s\Delta)\). Discard the minor coefficient to obtain a pure similarity or antisimi­larity with mean error at most
\[
\eta=e+R\,\frac{2Be}{s\Delta}.
\]
Its second and fourth moments differ from the target by at most \(2B\eta\) and \(4B^3\eta\), respectively. Writing \(P\) for its second moment and \(Q=-d\), \(|P+Q|\le(A^2+1)C\). The defect difference therefore is bounded by \(2B\eta(A^2+1)C+4B^3\eta\), since the difference of the squares of the second moments factors. Apply the division-free Lipschitz decoder (§4) with \(\kappa=s^4\), \(L=A^2\), and common error upper bound \([2B+2B(A^2+1)C+4B^3]\eta\). This proves the explicit nonlinearity/parameter inequality
\[
\boxed{
s^4\min(|c-d|,|\bar c-d|)
\le [2B+2B(A^2+1)C+4B^3]
(1+2BR/(s\Delta))e(2A^2+1).
}
\]
No vanishing moment is divided by. If the physical comparison supplies such fits with fixed positive \(s,\Delta\), bounded \(A,B,C,R\), and errors tending to zero, equality up to reflection follows. This is a conditional estimate, not a proof that the archive's renormalization carriers produce these fits. It also quantifies a lower bound on the mean non-affinity needed by a common map that disguises two distinct parameters.

Lean: leafwise_imp, realAverage_mono, realAverage_add, realAverage_scale, realAverage_const, realAverage_cast, average_sub, average_norm_le_realAverage, radialEnergy_real, square_error, fourth_error, averaged_difference_bound, mean_error_moments, mean_error_triangle, root_upper_bound, root_lower_bound, leafwise_three_steps, reference_cloud_radial_contrast, oriented_moment_error, nonlinear_chart_radial_rigidity. The extension is submitted for Lean kernel and transitive-axiom verification; no verification success for this extension is claimed until CI confirms it. The independent exact-arithmetic checker `check_nonlinear_chart.py` reproduces the reference-radius schedules and passed 588 oriented-error cases and 30 nonlinear two-shell cases locally (618 finite tests).

### 11. Relative contrast: the final proposed H4 interface

The quantitative bound does not actually require a uniform positive radial gap. For each pair \(c,d\), fix \(s,A,R,B\) with \(0<s\le1\le A\) and \(R,B\ge0\). For every tolerance \(\tau>0\), require a witness of the precise hypotheses in §10 with variable \(e\ge0\), \(\Delta>0\), both source populations, common observation map and real-linear fit, such that
\[
e+\frac{2BR\,e}{s\Delta}\le\tau.
\]
Thus when \(R,B\) are fixed, contrast may decay: \(e\to0\) and \(e/\Delta\to0\) suffice. This relative-error condition can be useful when the two populations themselves change through the tower. It is not necessary to keep a particular external reference seed or to assume a uniform radial gap. The exact three target harmonic readings are still required by this statement.

The bound in §10 forces \(d\in\{c,\bar c\}\) by choosing a tolerance smaller than the positive separation divided by the fixed coefficient. Lean's `RelativeCloudObservation` is precisely this explicit family of finite witnesses, not a parameter identity. Its conditional fiber endpoint is `connected_basis_of_relativeCloudObservation`: assuming a continuous monotone surjection from the actual Mandelbrot locus to a Hausdorff locally connected space, if each parameter in the selected fiber satisfies this pairwise observation interface (with constants allowed to depend on the pair), then the fiber is a singleton and the actual relative connected-open neighborhood basis follows. This reuses the proved compactness and monotone-fiber topology. It is a new sufficient condition to test against the protected tower, not a proof that the tower supplies it.

Lean: eq_or_conj_of_relativeCloudObservation, connected_basis_of_relativeCloudObservation. The first 80-declaration revision failed on two order-of-addition elaboration errors and two syntactic doc-comment/heartbeat-option conflicts. The repaired 82-declaration revision (b3fe2e0d4173623586e82025f823b17663e51ea2) passed the Lean build, model-to-geometry coverage, contribution intake and research validation; its full transitive-axiom audit subsequently passed (weighted workflow 48608998941). The earlier 60-declaration revision passed the complete axiom audit.

### 12. Referee checks: exact root census and logical scope

The recursion is now explicitly tied to the actual orbit polynomials in Lean. For an arbitrary other function choosing square roots, `average_root_choice_independent` proves equality of every average at every depth. `inverseLeaves_length` gives exactly \(2^n\) occurrences, `average_eq_leaf_sum` identifies the normalized integral, and `inverseLeaves_factorization` proves the monic polynomial identity
\[
\prod_{z\ \mathrm{in\ the\ leaf\ list}}(X-z)=f_c^{\circ n}(X)-w.
\]
The equality of polynomials includes algebraic root multiplicity, not just membership in a set. `orbitPolynomial_eval` ties the polynomial recursion to the existing `QuadraticEscape.orbit`. This removes the previously implicit polynomial identification. The root list may repeat the same value, exactly as required at critical collisions. `circleChart_minor_pos` and `circleChart_bijective` verify that the affine alias has a genuinely invertible planar chart for \(R>1\); it is not a projection onto a line.

The proposed relative observation interface has a particularly important limitation: on the radius-three parameter disk, `relativeCloudObservation_eq_iff` proves
\[
\mathrm{RelativeCloudObservation}(c,d;1,1,6,6)
\quad\Longleftrightarrow\quad d=c\ \text{or}\ d=\bar c.
\]
The reverse implication uses the two fixed reference populations from §10 and the identity or conjugation chart with zero fitting error. Consequently the interface is an exact reformulation of pairwise rigidity, not a logically weaker claim of a new MLC case. Its possible value lies in constructing its witnesses from independently established analytic dynamics; the equivalence itself gives no such construction. Similarly, `parameterIntensity_eq_iff` records exact classification of the magnitude pair. The intensity formula is discontinuous at zero; no continuity of this normalized magnitude pair is assumed in the fiber argument. The cross-defect estimate is the regular quantitative statement at zero.

The referee pass is an AI self-audit, not independent human peer review. Literature metadata and attributions were checked, the earlier archive Joukowski result is explicitly credited, and the three independent regression scripts were confirmed to exit zero in the repository intake workflow. The first referee extension exposed elaboration failures in the explicit coordinate inverse and the zero-error conjugation witnesses (workflow 48610788414); these were repaired without changing any theorem statement. The final referee additions are subject to the same build and axiom audit as the rest of the module. No status ledger change or claim of H4 closure is requested.

## Dependencies

H4_RIGIDITY is the target, not an assumption used to prove the algebra. No ledger closure requested. The actual Mandelbrot-locus compactness instance is imported from `QuadraticMixedSusceptibilityMLC.lean` solely for the final topology. The singleton-fiber-to-neighborhood-basis implication is imported from `QuadraticMonotoneFiberTopology.lean`. No external complex-dynamical result, rigidity theorem, landing theorem, equilibrium-measure convergence or canonical model theorem is needed for the finite algebra. The existing `ChebyshevFibers.lean` (`LoopsChebyshev.joukowski_step`, `joukowski_iterate`, `exterior_joukowski_bijOn`, `joukowski_normalization_error`) already establishes the classical underlying identity and its exterior geometry. Here the new comparison concerns the full balanced empirical populations, their real-affine alias and the common-chart radial-diversity test.

## Boundary

The balanced inverse clouds here consist of **all** inverse leaves of the actual global quadratic, counted with equal multiplicity. These are not selected KKL carriers, locally renormalized polynomial-like germs, arbitrary quasiconformal charts, or a choice of one inverse branch. It would be unjustified to assume that a marked tower supplies comparable clouds, or that a physical normalization bounds both scales. Even though the observable contains little data, constancy on a canonical fiber would require a new estimate and cannot be inferred from combinatorics alone. In particular, no statement about H1–H4 closure, UPTCR closure or MLC follows unconditionally. The finite identities and depth threshold do not imply a shrinking parameter puzzle, and no claim of worldwide mathematical novelty is made.

## Attribution

The Joukowski semiconjugacy between the squaring map and the Chebyshev quadratic is classical; the alias and shared-frame radial-contrast argument here are elementary applications, not a claim of worldwide priority. Complex moments and their similarity invariants are classical (for background, Abu-Mostafa and Psaltis, *Recognitive Aspects of Moment Invariants*, IEEE TPAMI 6(6) (1984), 698–706, doi:10.1109/TPAMI.1984.4767594; Ghorbel et al., *Image reconstruction from a complete set of similarity invariants extracted from complex moments*, Pattern Recognition Letters 27(12) (2006), 1361–1369, doi:10.1016/j.patrec.2006.01.001). Balanced preimage averages and their relation to moments are classical in complex dynamics (Barnsley, Geronimo and Harrington, *Geometry, electrostatic measure and orthogonal polynomials on Julia sets for polynomials*, Ergodic Theory and Dynamical Systems 3(4) (1983), 509–520, doi:10.1017/S0143385700002108). The present packet uses direct elementary proofs and combines these ideas into a sharp unknown-seed depth-two alias versus depth-three rigidity comparison, with a division-free Lipschitz error bound and an explicitly conditional H4 interface. No claim that these elementary identities or the general use of moment invariants are new. The prior archive's compactness and quotient topology are separately credited above.
