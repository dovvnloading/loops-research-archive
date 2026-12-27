import FastSatellites

/-!
# Repelling periodic points are landing points

1. `escape_le_circleAverage`: let `U` be a piece of the basin of infinity in a disc.  At points of
   `U` close to the center the escape rate is at most four times the average, over a circle, of the
   escape rate cut off outside `U`.
2. `exists_returning_piece`: let `g` be a contracting inverse branch of an iterate at `y`.  The
   pieces of the basin that contain `x, g x, g (g x), …` cannot all be different: disjoint pieces
   take a vanishing part of the circle, and by step 1 their escape rates would shrink faster than
   `g` allows.
3. `lands_of_repelling`: so a path in the basin leads from some point `x` to its image under an
   iterate of `g`.  Its lift to the right half plane converges to a point of the imaginary axis,
   which gives a periodic ray, and that ray lands at `y`.
-/

open Set Filter Topology QuadraticEscape Real
namespace RepellingLanding
open RayLanding JuliaExterior MandelbrotConnected

section Majorant
open Polynomial

/-- Trigonometric polynomials are sums of a polynomial and a conjugate polynomial. -/
theorem exists_poly_conj {T : ℝ} {g : C(AddCircle T, ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (@fourier T))) :
    ∃ p q : ℂ[X], ∀ x, g x = p.eval (fourier 1 x) + (starRingEnd ℂ) (q.eval (fourier 1 x)) := by
  have hpow : ∀ (k : ℕ) (x : AddCircle T), fourier (k : ℤ) x = (fourier 1 x : ℂ) ^ k := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [fourier_add, ih, pow_succ]
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, rfl⟩ := hg
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨X ^ k, 0, fun x => by rw [eval_pow, eval_X, hpow]; simp⟩
    · exact ⟨0, X ^ k, fun x => by rw [eval_pow, eval_X, fourier_neg, hpow]; simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, q, hp⟩ := hf
    obtain ⟨p', q', hq⟩ := hg
    exact ⟨p + p', q + q', fun x => by simp [hp, hq]; ring⟩
  | smul a g _ hg =>
    obtain ⟨p, q, hp⟩ := hg
    exact ⟨C a * p, C ((starRingEnd ℂ) a) * q, fun x => by simp [hp]; ring⟩

/-- A continuous function on a circle lies below the real part of a polynomial, and close to it. -/
theorem exists_majorant {v : ℂ → ℝ} {y : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : ContinuousOn v (Metric.sphere y r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ w ∈ Metric.sphere y r, v w ≤ (p.eval (w - y)).re ∧ (p.eval (w - y)).re ≤ v w + ε := by
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hsph : ∀ x : AddCircle (2 * π), y + r * fourier 1 x ∈ Metric.sphere y r := fun x => by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, fourier_apply, Circle.norm_coe, mul_one]
  let f : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x => ((v (y + r * fourier 1 x) + ε / 2 : ℝ) : ℂ), by
      refine Complex.continuous_ofReal.comp (Continuous.add ?_ continuous_const)
      exact hv.comp_continuous (by fun_prop) hsph⟩
  have hf : f ∈ (Submodule.span ℂ (range (@fourier (2 * π)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (half_pos hε)
  obtain ⟨p, q, hpq⟩ := exists_poly_conj hg
  refine ⟨(p + q).comp (C (r : ℂ)⁻¹ * X), fun w hw => ?_⟩
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu : ‖(r : ℂ)⁻¹ * (w - y)‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, mem_sphere_iff_norm.1 hw,
      inv_mul_cancel₀ hr.ne']
  obtain ⟨x, hx⟩ : ∃ x : AddCircle (2 * π), fourier 1 x = (r : ℂ)⁻¹ * (w - y) := by
    refine ⟨((Complex.arg ((r : ℂ)⁻¹ * (w - y)) : ℝ) : AddCircle (2 * π)), ?_⟩
    rw [fourier_coe_apply]
    have h1 := Complex.norm_mul_exp_arg_mul_I ((r : ℂ)⁻¹ * (w - y))
    rw [hu, Complex.ofReal_one, one_mul] at h1
    rw [← h1]
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [h1]
    push_cast
    field_simp
  have h2 : ‖f x - g x‖ < ε / 2 := by
    have := ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
    rw [dist_eq_norm] at this
    exact this.trans_lt hfg
  have h3 : f x = ((v w + ε / 2 : ℝ) : ℂ) := by
    change ((v (y + r * fourier 1 x) + ε / 2 : ℝ) : ℂ) = _
    rw [hx, mul_inv_cancel_left₀ hr0, add_sub_cancel]
  have h4 : (((p + q).comp (C (r : ℂ)⁻¹ * X)).eval (w - y)).re = (g x).re := by
    rw [hpq, eval_comp, eval_mul, eval_C, eval_X, ← hx, eval_add, Complex.add_re, Complex.add_re,
      Complex.conj_re]
  have h5 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2)
  rw [Complex.sub_re, h3, Complex.ofReal_re] at h5
  rw [h4]
  constructor <;> linarith [h5.1, h5.2]

end Majorant

/-- The escape rate on a piece `U` of the basin inside a disc lies below any harmonic polynomial
that lies above it on the circle. -/
theorem escape_le_of_circle {c : ℂ} (hc : c ∈ bounded) {U : Set ℂ} (hU : IsOpen U)
    (hUb : U ⊆ basin c) {y : ℂ} {r : ℝ} (hr : 0 < r)
    (hbd : ∀ w ∈ closure U ∩ Metric.closedBall y r, 0 < escape c w → w ∈ U)
    {p : Polynomial ℂ} (hp0 : ∀ w ∈ Metric.sphere y r, 0 ≤ (p.eval (w - y)).re)
    (hp : ∀ w ∈ Metric.sphere y r, w ∈ U → escape c w ≤ (p.eval (w - y)).re) {z : ℂ} (hz : z ∈ U)
    (hzr : z ∈ Metric.ball y r) : escape c z ≤ (p.eval (z - y)).re := by
  have hcont := continuous_escape_right c
  have hpd : Differentiable ℂ fun w => Complex.exp (-(p.eval (w - y))) := by
    have : Differentiable ℂ fun w => p.eval (w - y) :=
      p.differentiable.comp (differentiable_id.sub_const y)
    exact this.neg.cexp
  have hpn : ∀ w, ‖Complex.exp (-(p.eval (w - y)))‖ = Real.exp (-(p.eval (w - y)).re) := fun w => by
    rw [Complex.norm_exp, Complex.neg_re]
  have hin : ∀ w ∈ Metric.closedBall y r, 0 ≤ (p.eval (w - y)).re := by
    intro w hw
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball y r) (C := 1)
      Metric.isBounded_ball (f := fun w => Complex.exp (-(p.eval (w - y)))) hpd.diffContOnCl
      (fun w hw => by
        rw [frontier_ball y hr.ne'] at hw
        rw [hpn, Real.exp_le_one_iff]; linarith [hp0 w hw])
      (by rw [closure_ball y hr.ne']; exact hw)
    rw [hpn, Real.exp_le_one_iff] at h1
    linarith
  have hz0 : 0 < escape c z := hUb hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min ε (escape c z / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδz : δ < escape c z := (min_le_right _ _).trans_lt (half_lt_self hz0)
  set O : Set ℂ := (U ∩ Metric.ball y r) ∩ {w | δ < escape c w} with hO
  have hOo : IsOpen O := (hU.inter Metric.isOpen_ball).inter (isOpen_level c δ)
  have hcl : ∀ w ∈ closure O, w ∈ U ∧ w ∈ Metric.closedBall y r ∧ δ ≤ escape c w := by
    intro w hw
    have h1 : w ∈ closure U := closure_mono (fun _ h => h.1.1) hw
    have h2 : w ∈ Metric.closedBall y r :=
      closure_minimal (fun _ h => Metric.ball_subset_closedBall h.1.2) Metric.isClosed_closedBall hw
    have h3 : δ ≤ escape c w :=
      closure_minimal (fun x h => (show δ < escape c x from h.2).le)
        (isClosed_le continuous_const hcont) hw
    exact ⟨hbd w ⟨h1, h2⟩ (hδ0.trans_le h3), h2, h3⟩
  have hdiff : DiffContOnCl ℂ (fun w => phi c w * Complex.exp (-(p.eval (w - y)))) O := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    exact (((isExterior_phi hc).differentiableAt (hUb (hcl w hw).1)).mul
      (hpd w)).differentiableWithinAt
  have hnorm : ∀ w ∈ U, ‖phi c w * Complex.exp (-(p.eval (w - y)))‖ =
      Real.exp (escape c w - (p.eval (w - y)).re) := fun w hw => by
    rw [norm_mul, (isExterior_phi hc).norm_eq w (hUb hw), hpn, ← Real.exp_add, ← sub_eq_add_neg]
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := O) (C := Real.exp δ)
    (Metric.isBounded_ball.subset fun _ h => h.1.2) hdiff (fun w hw => by
      rw [hOo.frontier_eq] at hw
      obtain ⟨k1, k2, k3⟩ := hcl w hw.1
      rw [hnorm w k1]
      refine Real.exp_le_exp.2 ?_
      by_cases h : w ∈ Metric.sphere y r
      · linarith [hp w h k1]
      · have h4 : w ∈ Metric.ball y r := by
          rw [Metric.mem_ball]; exact lt_of_le_of_ne (Metric.mem_closedBall.1 k2) h
        have h5 : escape c w ≤ δ := by
          by_contra h6
          exact hw.2 ⟨⟨k1, h4⟩, not_le.1 h6⟩
        linarith [hin w k2])
    (subset_closure (show z ∈ O from ⟨⟨hz, hzr⟩, hδz⟩))
  rw [hnorm z hz, Real.exp_le_exp] at h1
  linarith [min_le_left ε (escape c z / 2)]

/-- **A piece of the basin that takes little room on a circle has low escape rates inside.** -/
theorem escape_le_circleAverage {c : ℂ} (hc : c ∈ bounded) {U : Set ℂ} (hU : IsOpen U)
    (hUb : U ⊆ basin c) {y : ℂ} {r : ℝ} (hr : 0 < r)
    (hbd : ∀ w ∈ closure U ∩ Metric.closedBall y r, 0 < escape c w → w ∈ U)
    {z : ℂ} (hz : z ∈ U) (hzr : ‖z - y‖ ≤ r / 2) :
    escape c z ≤ 4 * circleAverage (U.indicator (escape c)) y r := by
  classical
  have hcont := continuous_escape_right c
  set v := U.indicator (escape c) with hv
  have hv0 : ∀ w, 0 ≤ v w := fun w => indicator_nonneg (fun _ _ => escape_nonneg c _) w
  have hvc : ContinuousOn v (Metric.closedBall y r) := by
    intro w hw
    by_cases h : w ∈ U
    · have : v =ᶠ[𝓝 w] escape c := by
        filter_upwards [hU.mem_nhds h] with x hx using indicator_of_mem hx _
      exact (hcont.continuousAt.congr this.symm).continuousWithinAt
    · by_cases h' : w ∈ closure U
      · have h0 : escape c w = 0 := by
          by_contra h1
          exact h (hbd w ⟨h', hw⟩ (lt_of_le_of_ne (escape_nonneg c w) (Ne.symm h1)))
        have hvw : v w = 0 := indicator_of_notMem h _
        refine ContinuousAt.continuousWithinAt ?_
        rw [ContinuousAt, hvw]
        have h2 : Tendsto (escape c) (𝓝 w) (𝓝 0) := by rw [← h0]; exact hcont.tendsto w
        exact squeeze_zero hv0 (fun x => indicator_le_self' (fun _ _ => escape_nonneg c _) x) h2
      · have : v =ᶠ[𝓝 w] fun _ => 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h'] with x hx
          exact indicator_of_notMem (fun hx' => hx (subset_closure hx')) _
        exact (continuousAt_const.congr this.symm).continuousWithinAt
  have hvs : ContinuousOn v (Metric.sphere y r) := hvc.mono Metric.sphere_subset_closedBall
  have hri : |r| = r := abs_of_pos hr
  have hvi : CircleIntegrable v y r := ContinuousOn.circleIntegrable hr.le hvs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_majorant hr hvs (show 0 < ε / 4 by positivity)
  have hzb : z ∈ Metric.ball y r := by rw [mem_ball_iff_norm]; linarith
  have h1 := escape_le_of_circle hc hU hUb hr hbd (p := p)
    (fun w hw => (hv0 w).trans (hp w hw).1)
    (fun w hw hwU => by have := (hp w hw).1; rwa [hv, indicator_of_mem hwU] at this) hz hzb
  set h : ℂ → ℝ := fun w => (p.eval (w - y)).re with hh
  have hhc : Continuous h := Complex.continuous_re.comp (p.continuous.comp (by fun_prop))
  have hharm : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall y r) := fun w _ => by
    refine AnalyticAt.harmonicAt_re (f := fun w => p.eval (w - y)) ?_
    exact (p.differentiable.comp (differentiable_id.sub_const y)).analyticAt w
  have h2 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hharm hzb
  have hker : ∀ w ∈ Metric.sphere y r, poissonKernel y z w ≤ 4 ∧ 0 ≤ poissonKernel y z w := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have k1 : r / 2 ≤ ‖w - y - (z - y)‖ := by
      have := norm_sub_norm_le (w - y) (z - y); linarith
    have k2 := norm_nonneg (z - y)
    rw [poissonKernel_def, hw]
    constructor
    · rw [div_le_iff₀ (by nlinarith)]; nlinarith
    · exact div_nonneg (by nlinarith) (by positivity)
  have h3 : circleAverage (poissonKernel y z • h) y r ≤ circleAverage (fun w => 4 * h w) y r := by
    refine circleAverage_mono ?_ ?_ fun w hw => ?_
    · refine ContinuousOn.circleIntegrable hr.le (ContinuousOn.mul ?_ hhc.continuousOn)
      have : poissonKernel y z = fun w => (‖w - y‖ ^ 2 - ‖z - y‖ ^ 2) / ‖w - y - (z - y)‖ ^ 2 := rfl
      rw [this]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
      rw [mem_sphere_iff_norm] at hw
      have := norm_sub_norm_le (w - y) (z - y)
      have : 0 < ‖w - y - (z - y)‖ := by linarith
      positivity
    · exact ContinuousOn.circleIntegrable hr.le (by fun_prop)
    · rw [hri] at hw
      have := hker w hw
      have h0 : 0 ≤ h w := (hv0 w).trans (hp w hw).1
      change poissonKernel y z w * h w ≤ 4 * h w
      nlinarith
  have h4 : circleAverage (fun w => 4 * h w) y r ≤ circleAverage (fun w => 4 * v w + ε) y r := by
    refine circleAverage_mono (ContinuousOn.circleIntegrable hr.le (by fun_prop))
      (ContinuousOn.circleIntegrable hr.le (by fun_prop)) fun w hw => ?_
    rw [hri] at hw
    have := (hp w hw).2
    change 4 * (p.eval (w - y)).re ≤ _
    linarith
  have h5 : circleAverage (fun w => 4 * v w + ε) y r = 4 * circleAverage v y r + ε := by
    rw [circleAverage_fun_add (f₁ := fun w => 4 * v w) (f₂ := fun _ => ε)
      (ContinuousOn.circleIntegrable hr.le (by fun_prop)) (circleIntegrable_const _ _ _),
      circleAverage_const]
    congr 1
    exact circleAverage_fun_smul (a := (4 : ℝ)) (f := v) (c := y) (R := r)
  rw [h2] at h3
  linarith


/-- Disjoint sets take a vanishing part of a circle. -/
theorem tendsto_circle_share {U : ℕ → Set ℂ} (hU : ∀ m, IsOpen (U m))
    (hd : Pairwise (Function.onFun Disjoint U)) (y : ℂ) (r : ℝ) :
    Tendsto (fun m => circleAverage ((U m).indicator fun _ => (1 : ℝ)) y r) atTop (𝓝 0) := by
  have hint : ∀ m, CircleIntegrable ((U m).indicator fun _ => (1 : ℝ)) y r := by
    intro m
    have hmeas : Measurable fun θ : ℝ => (U m).indicator (fun _ => (1 : ℝ)) (circleMap y r θ) :=
      (measurable_const.indicator (hU m).measurableSet).comp (continuous_circleMap y r).measurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    rw [norm_one]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  have h0 : ∀ m, 0 ≤ circleAverage ((U m).indicator fun _ => (1 : ℝ)) y r := fun m =>
    circleAverage_nonneg_of_nonneg fun w _ => indicator_nonneg (fun _ _ => zero_le_one) w
  refine (summable_of_sum_range_le (c := 1) h0 fun M => ?_).tendsto_atTop_zero
  rw [← circleAverage_sum fun i _ => hint i]
  refine circleAverage_mono_on_of_le_circle (CircleIntegrable.sum _ fun i _ => hint i) fun w _ => ?_
  rw [Finset.sum_apply]
  by_cases h : ∃ i ∈ Finset.range M, w ∈ U i
  · obtain ⟨i, hi, hw⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
      (fun h' => disjoint_left.1 (hd hj) h' hw) _) (fun h => absurd hi h)]
    exact indicator_le_self' (fun _ _ => zero_le_one) w
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _]
    exact zero_le_one

/-- The piece of the basin in a disc that contains `x`. -/
def piece (c y : ℂ) (R : ℝ) (x : ℂ) : Set ℂ := connectedComponentIn (basin c ∩ Metric.ball y R) x

/-- **Under a contracting inverse branch some piece of the basin comes back to itself.** -/
theorem exists_returning_piece {c : ℂ} (hc : c ∈ bounded) {n : ℕ} {y : ℂ} {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hgc : ContinuousOn g (Metric.ball y R))
    (hgm : ∀ w ∈ Metric.ball y R, ‖g w - y‖ ≤ R / 4)
    (hg : ∀ w ∈ Metric.ball y R, orbit c n (g w) = w) {x : ℂ} (hx : x ∈ basin c)
    (hxR : x ∈ Metric.ball y R) :
    ∃ i k, 0 < k ∧ g^[k] (g^[i] x) ∈ piece c y R (g^[i] x) ∧ g^[i] x ∈ basin c ∧
      g^[i] x ∈ Metric.ball y R := by
  have hcont := continuous_escape_right c
  have hgB : ∀ w ∈ Metric.ball y R, g w ∈ Metric.ball y R := fun w hw => by
    rw [mem_ball_iff_norm]; linarith [hgm w hw]
  have hgG : ∀ w ∈ Metric.ball y R, escape c w = 2 ^ n * escape c (g w) := fun w hw => by
    conv_lhs => rw [← hg w hw, escape_iterate]
  have hgb : ∀ w ∈ basin c ∩ Metric.ball y R, g w ∈ basin c ∩ Metric.ball y R := by
    rintro w ⟨hw, hwR⟩
    refine ⟨?_, hgB w hwR⟩
    have h1 : 0 < escape c w := hw
    rw [hgG w hwR] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hxm : ∀ m, g^[m] x ∈ basin c ∩ Metric.ball y R := by
    intro m
    induction m with
    | zero => exact ⟨hx, hxR⟩
    | succ m ih => rw [Function.iterate_succ_apply']; exact hgb _ ih
  set U : ℕ → Set ℂ := fun m => piece c y R (g^[m] x) with hU
  have hopen : IsOpen (basin c ∩ Metric.ball y R) := (isOpen_basin c).inter Metric.isOpen_ball
  have hUo : ∀ m, IsOpen (U m) := fun m => hopen.connectedComponentIn
  have hUs : ∀ m, U m ⊆ basin c ∩ Metric.ball y R := fun m => connectedComponentIn_subset _ _
  have hxU : ∀ m, g^[m] x ∈ U m := fun m => mem_connectedComponentIn (hxm m)
  by_contra hcon
  push Not at hcon
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    have key : ∀ i j, i < j → Disjoint (U i) (U j) := by
      intro i j hij
      refine disjoint_left.2 fun w hw hw' => ?_
      have h1 : U i = U j :=
        (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm
      refine hcon i (j - i) (by omega) ?_ (hxm i).1 (hxm i).2
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      change _ ∈ U i
      rw [h1]; exact hxU j
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hgU : ∀ m, ∀ w ∈ U m, g w ∈ U (m + 1) := by
    intro m w hw
    have h1 : IsPreconnected (g '' U m) :=
      isPreconnected_connectedComponentIn.image _ (hgc.mono fun z hz => (hUs m hz).2)
    have h2 : g '' U m ⊆ basin c ∩ Metric.ball y R := by
      rintro _ ⟨z, hz, rfl⟩; exact hgb z (hUs m hz)
    have h3 : g^[m + 1] x ∈ g '' U m := ⟨_, hxU m, (Function.iterate_succ_apply' _ _ _).symm⟩
    exact h1.subset_connectedComponentIn h3 h2 ⟨w, hw, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ w ∈ Metric.closedBall y R, escape c w ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun w hw => (le_abs_self _).trans (hC w hw)⟩
  have hC0 : 0 ≤ C := (escape_nonneg c y).trans (hC y (Metric.mem_closedBall_self hR.le))
  have hr : 0 < R / 2 := half_pos hR
  have hbd : ∀ m, ∀ w ∈ closure (U m) ∩ Metric.closedBall y (R / 2), 0 < escape c w → w ∈ U m := by
    rintro m w ⟨hw, hwr⟩ h0
    have hwb : w ∈ basin c ∩ Metric.ball y R :=
      ⟨h0, Metric.closedBall_subset_ball (half_lt_self hR) hwr⟩
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hw _ hopen.connectedComponentIn
      (mem_connectedComponentIn hwb)
    have : U m = connectedComponentIn (basin c ∩ Metric.ball y R) w :=
      (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm
    rw [this]; exact mem_connectedComponentIn hwb
  have hshare := tendsto_circle_share hUo hdisj y (R / 2)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hshare.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * 2 ^ n) by positivity)))
  have hstep : ∀ j : ℕ, ∀ m ≥ m₀, ∀ w ∈ U m, escape c w ≤ C / 2 ^ j := by
    intro j
    induction j with
    | zero =>
      intro m _ w hw
      rw [pow_zero, div_one]
      exact hC w (Metric.ball_subset_closedBall (hUs m hw).2)
    | succ j ih =>
      intro m hm w hw
      have h1 := escape_le_circleAverage hc (hUo (m + 1)) (fun z hz => (hUs _ hz).1) hr (hbd (m + 1))
        (hgU m w hw) (by have := hgm w (hUs m hw).2; linarith)
      have h2 : circleAverage ((U (m + 1)).indicator (escape c)) y (R / 2) ≤
          C / 2 ^ j * circleAverage ((U (m + 1)).indicator fun _ => (1 : ℝ)) y (R / 2) := by
        rw [← smul_eq_mul, ← circleAverage_fun_smul]
        have hmeas : ∀ f : ℂ → ℝ, Measurable f → (∃ K, ∀ θ, ‖(U (m + 1)).indicator f (circleMap y (R / 2) θ)‖ ≤ K) →
            CircleIntegrable ((U (m + 1)).indicator f) y (R / 2) := by
          rintro f hf ⟨K, hK⟩
          have : Measurable fun θ : ℝ => (U (m + 1)).indicator f (circleMap y (R / 2) θ) :=
            (hf.indicator (hUo _).measurableSet).comp (continuous_circleMap y _).measurable
          refine (intervalIntegrable_const (c := K)).mono_fun this.aestronglyMeasurable
            (Eventually.of_forall fun θ => (hK θ).trans (le_abs_self K))
        refine circleAverage_mono ?_ ?_ fun z _ => ?_
        · refine hmeas _ hcont.measurable ⟨C, fun θ => ?_⟩
          by_cases h : circleMap y (R / 2) θ ∈ U (m + 1)
          · rw [indicator_of_mem h, Real.norm_of_nonneg (escape_nonneg c _)]
            exact hC _ (Metric.ball_subset_closedBall (hUs _ h).2)
          · rw [indicator_of_notMem h, norm_zero]; exact hC0
        · refine CircleIntegrable.const_smul (hmeas _ measurable_const ⟨1, fun θ => ?_⟩)
          exact (norm_indicator_le_norm_self _ _).trans (by simp)
        · by_cases h : z ∈ U (m + 1)
          · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul, mul_one]
            exact ih (m + 1) (by omega) z h
          · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
      have h3 := (hm₀ (m + 1) (by omega)).le
      have h4 : 0 ≤ C / 2 ^ j := by positivity
      rw [hgG w (hUs m hw).2]
      calc 2 ^ n * escape c (g w)
          ≤ 2 ^ n * (4 * (C / 2 ^ j * (1 / (8 * 2 ^ n)))) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 h4)) (by norm_num)
        _ = C / 2 ^ (j + 1) := by rw [pow_succ]; field_simp; ring
  have hlim : Tendsto (fun j : ℕ => C / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h5 : escape c (g^[m₀] x) ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun j => hstep j m₀ le_rfl _ (hxU m₀))
  exact absurd (hxm m₀).1 (not_lt.2 h5)


/-- A contracting inverse branch at a strongly repelling fixed point. -/
theorem exists_contracting_branch {c y : ℂ} {n : ℕ} (hfix : orbit c n y = y)
    (hl : 8 ≤ ‖deriv (orbit c n) y‖) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (g : ℂ → ℂ) (R : ℝ), 0 < R ∧ R ≤ R₀ ∧ ContinuousOn g (Metric.ball y R) ∧
      (∀ w ∈ Metric.ball y R, ‖g w - y‖ ≤ ‖w - y‖ / 4) ∧
      ∀ w ∈ Metric.ball y R, orbit c n (g w) = w := by
  set lam := deriv (orbit c n) y with hlam
  have hlam0 : lam ≠ 0 := norm_pos_iff.1 (by linarith)
  have hs : HasStrictDerivAt (orbit c n) lam y :=
    ((differentiable_orbit c n).analyticAt y).hasStrictDerivAt
  set H := (hs.hasStrictFDerivAt_equiv hlam0).toOpenPartialHomeomorph (orbit c n) with hH
  have hHc : ∀ z, H z = orbit c n z := fun z => rfl
  have hysrc : y ∈ H.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hytgt : y ∈ H.target := by
    have := H.map_source hysrc
    rwa [hHc, hfix] at this
  have hgy : H.symm y = y := by
    have := H.left_inv hysrc
    rwa [hHc, hfix] at this
  have hder : HasStrictDerivAt H.symm lam⁻¹ y := by
    have := hs.to_localInverse hlam0
    rw [hfix] at this
    exact this
  have h1 := (hasDerivAt_iff_isLittleO.1 hder.hasDerivAt).def (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (H.open_target.mem_nhds hytgt) h1)
  refine ⟨H.symm, min r R₀, by positivity, min_le_right _ _, ?_, ?_, ?_⟩
  · exact H.continuousOn_symm.mono fun w hw =>
      (hr' (Metric.ball_subset_ball (min_le_left _ _) hw)).1
  · intro w hw
    have h2 := (hr' (Metric.ball_subset_ball (min_le_left _ _) hw)).2
    change ‖H.symm w - H.symm y - (w - y) • lam⁻¹‖ ≤ 1 / 8 * ‖w - y‖ at h2
    rw [hgy] at h2
    have h3 : ‖(w - y) • lam⁻¹‖ ≤ ‖w - y‖ / 8 := by
      rw [norm_smul, norm_inv, ← div_eq_mul_inv]
      gcongr
    have h4 := norm_sub_norm_le (H.symm w - y) ((w - y) • lam⁻¹)
    linarith
  · intro w hw
    exact H.right_inv (hr' (Metric.ball_subset_ball (min_le_left _ _) hw)).1

theorem escape_eq_zero_of_periodic {c y : ℂ} {P : ℕ} (hP : 0 < P) (hfix : orbit c P y = y) :
    escape c y = 0 := by
  have h1 := escape_iterate c y P
  rw [hfix] at h1
  have h2 : (2 : ℝ) ≤ 2 ^ P := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ P := pow_le_pow_right₀ one_le_two hP
  nlinarith [escape_nonneg c y]

/-- Points that escape come arbitrarily close to a repelling point. -/
theorem exists_basin_near {c y : ℂ} (hc : ‖c‖ ≤ 3) {P : ℕ} (hfix : orbit c P y = y)
    (hl : 1 < ‖deriv (orbit c P) y‖) {R : ℝ} (hR : 0 < R) :
    ∃ x ∈ basin c, x ∈ Metric.ball y R := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ w ∈ Metric.ball y R, escape c w = 0 := fun w hw => by
    by_contra h
    exact hcon w (lt_of_le_of_ne (escape_nonneg c w) (Ne.symm h)) hw
  have h1 : ∀ j : ℕ, ‖deriv (orbit c P) y‖ ^ j ≤ 3 / (R / 2) := by
    intro j
    rw [← norm_pow, ← deriv_orbit_mul_of_fixed hfix]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
      (differentiable_orbit c _).diffContOnCl fun w hw => ?_
    refine norm_le_three hc ?_
    rw [escape_iterate, h0 w (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball (half_lt_self hR)) hw), mul_zero]
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hl).eventually_gt_atTop (3 / (R / 2))).exists
  exact absurd hj (not_lt.2 (h1 j))

/-- Lifts under an iterate on the basin are unique. -/
theorem lift_unique {c : ℂ} (hc : c ∈ bounded) (M : ℕ) {a b : unitInterval → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ t, a t ∈ basin c) (hbb : ∀ t, b t ∈ basin c)
    (h : ∀ t, orbit c M (a t) = orbit c M (b t)) (h0 : a 0 = b 0) (t : unitInterval) :
    a t = b t := by
  have hphi : ∀ d : unitInterval → ℂ, Continuous d → (∀ t, d t ∈ basin c) →
      Continuous fun t => phi c (d t) := fun d hd hdb => by
    refine continuous_iff_continuousAt.2 fun s => ?_
    exact ((isExterior_phi hc).differentiableAt (hdb s)).continuousAt.comp hd.continuousAt
  have hne : ∀ t, phi c (b t) ≠ 0 := fun t => (isExterior_phi hc).ne_zero (hbb t)
  have hfin : {z : ℂ | z ^ 2 ^ M = 1}.Finite := by
    refine (Polynomial.nthRoots (2 ^ M) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (pow_pos two_pos M)] using hz
  have h1 := isPreconnected_univ.constant_of_mapsTo (S := (univ : Set unitInterval))
    (T := {z : ℂ | z ^ 2 ^ M = 1}) hfin.isDiscrete (f := fun t => phi c (a t) / phi c (b t))
    ((hphi a ha hab).div (hphi b hb hbb) hne).continuousOn (fun s _ => by
      change (phi c (a s) / phi c (b s)) ^ 2 ^ M = 1
      rw [div_pow, ← phi_iterate hc (hab s), ← phi_iterate hc (hbb s), h s, div_self]
      rw [phi_iterate hc (hbb s)]; exact pow_ne_zero _ (hne s)) (mem_univ t) (mem_univ 0)
  simp only [h0, div_self (hne 0)] at h1
  rw [div_eq_one_iff_eq (hne t)] at h1
  exact (phi_bijOn hc).injOn (hab t) (hbb t) h1

/-- **Every repelling periodic point is the landing point of a periodic ray.** -/
theorem lands_of_repelling {c : ℂ} (hc : c ∈ bounded) {P : ℕ} (hP : 0 < P) {y : ℂ}
    (hfix : orbit c P y = y) (hl : 1 < ‖deriv (orbit c P) y‖) :
    ∃ (e : ℂ) (k : ℕ), 0 < k ∧ ‖e‖ = 1 ∧ e ^ 2 ^ (P * k) = e ∧ Lands c e y := by
  have hc3 := bounded_norm hc
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ 8 ≤ ‖deriv (orbit c P) y‖ ^ N := by
    obtain ⟨N, h1, h2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hl).eventually_ge_atTop 8).and
      (eventually_gt_atTop 0)).exists
    exact ⟨N, h2, h1⟩
  set n := P * N with hn
  have hn0 : 0 < n := Nat.mul_pos hP hN0
  have hfixn : orbit c n y = y := orbit_mul_of_fixed hfix N
  obtain ⟨g, R, hR, -, hgc, hgq, hg⟩ := exists_contracting_branch hfixn
    (by rw [hn, deriv_orbit_mul_of_fixed hfix, norm_pow]; exact hN) one_pos
  obtain ⟨x₀, hx₀, hx₀R⟩ := exists_basin_near hc3 hfix hl hR
  obtain ⟨i, k, hk, hret, hxb, hxR⟩ := exists_returning_piece hc hR hgc
    (fun w hw => (hgq w hw).trans (by rw [mem_ball_iff_norm] at hw; linarith)) hg hx₀ hx₀R
  set x := g^[i] x₀ with hx
  have hgB : ∀ w ∈ Metric.ball y R, g w ∈ Metric.ball y R := fun w hw => by
    have h1 := hgq w hw
    rw [mem_ball_iff_norm] at hw ⊢; linarith [norm_nonneg (w - y)]
  have hopen : IsOpen (basin c ∩ Metric.ball y R) := (isOpen_basin c).inter Metric.isOpen_ball
  -- iterates of the branch
  have hgj : ∀ j, ContinuousOn g^[j] (Metric.ball y R) ∧
      ∀ w ∈ Metric.ball y R, g^[j] w ∈ Metric.ball y R ∧ ‖g^[j] w - y‖ ≤ ‖w - y‖ / 4 ^ j ∧
        orbit c (n * j) (g^[j] w) = w := by
    intro j
    induction j with
    | zero => exact ⟨continuousOn_id, fun w hw => ⟨hw, by simp, rfl⟩⟩
    | succ j ih =>
      refine ⟨?_, fun w hw => ?_⟩
      · rw [Function.iterate_succ']
        exact hgc.comp ih.1 fun w hw => (ih.2 w hw).1
      · obtain ⟨h1, h2, h3⟩ := ih.2 w hw
        rw [Function.iterate_succ_apply']
        refine ⟨hgB _ h1, (hgq _ h1).trans ?_, ?_⟩
        · rw [pow_succ, ← div_div]; gcongr
        · rw [Nat.mul_succ, orbit_add', hg _ h1, h3]
  set M := n * k with hM
  have hM0 : 0 < M := Nat.mul_pos hn0 hk
  set G := g^[k] with hG
  have hGj : ∀ j, G^[j] = g^[k * j] := fun j => (Function.iterate_mul g k j).symm
  -- the path
  have hVo : IsOpen (piece c y R x) := hopen.connectedComponentIn
  have hxV : x ∈ piece c y R x := mem_connectedComponentIn ⟨hxb, hxR⟩
  have hVs : piece c y R x ⊆ basin c ∩ Metric.ball y R := connectedComponentIn_subset _ _
  obtain ⟨γ, hγ⟩ := ((hVo.isConnected_iff_isPathConnected).1
    ⟨⟨x, hxV⟩, isPreconnected_connectedComponentIn⟩).joinedIn x hxV _ hret
  have hγb : ∀ t, γ t ∈ basin c := fun t => (hVs (hγ t)).1
  have hγR : ∀ t, γ t ∈ Metric.ball y R := fun t => (hVs (hγ t)).2
  have hphine : ∀ t, phi c (γ t) ≠ 0 := fun t => (isExterior_phi hc).ne_zero (hγb t)
  have hphic : Continuous fun t => phi c (γ t) := continuous_iff_continuousAt.2 fun s =>
    ((isExterior_phi hc).differentiableAt (hγb s)).continuousAt.comp γ.continuous.continuousAt
  set u₀ := Complex.log (phi c x) with hu₀
  have hxne : phi c x ≠ 0 := (isExterior_phi hc).ne_zero hxb
  obtain ⟨Γ, hΓ, hΓ0⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    (⟨fun t => ⟨phi c (γ t), hphine t⟩, by fun_prop⟩ : C(unitInterval, {z : ℂ // z ≠ 0})) u₀ (by
      apply Subtype.ext
      change phi c (γ 0) = Complex.exp u₀
      rw [γ.source, hu₀, Complex.exp_log hxne])
  have hΓe : ∀ t, Complex.exp (Γ t) = phi c (γ t) := fun t => congrArg Subtype.val (congrFun hΓ t)
  have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
  have hray1 : ∀ ζ, ray c 1 ζ = psi c (Complex.exp ζ) := fun ζ => by rw [ray, mul_one]
  have hΓre : ∀ t, 0 < (Γ t).re := fun t => by
    have h1 := (isExterior_phi hc).one_lt (hγb t)
    rw [← hΓe, Complex.norm_exp] at h1
    exact Real.one_lt_exp_iff.1 h1
  have hbase : ∀ t, ray c 1 (Γ t) = γ t := fun t => by rw [hray1, hΓe, psi_phi hc (hγb t)]
  set q : ℂ := 2 ^ M with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, q * Γ 1 = u₀ + m * (2 * π * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    have h1 : Complex.exp (q * Γ 1) = Complex.exp (Γ 1) ^ 2 ^ M := by
      rw [← Complex.exp_nat_mul, hq]; push_cast; rfl
    rw [h1, hΓe, γ.target, ← phi_iterate hc (hVs hret).1, ((hgj k).2 x hxR).2.2, hu₀,
      Complex.exp_log hxne]
  set A : ℂ → ℂ := fun u => (u + m * (2 * π * Complex.I)) / q with hA
  have hAc : Continuous A := by simp only [hA]; fun_prop
  have hqre : ∀ z : ℂ, (z / q).re = z.re / 2 ^ M := fun z => by
    have : q = ((2 ^ M : ℝ) : ℂ) := by rw [hq]; push_cast; rfl
    rw [this, Complex.div_ofReal_re]
  have hAre : ∀ u, (A u).re = u.re / 2 ^ M := fun u => by
    simp only [hA]
    rw [hqre, Complex.add_re]
    congr 1
    have : ((m : ℂ) * (2 * π * Complex.I)).re = 0 := by simp
    rw [this, add_zero]
  have hAjre : ∀ j u, 0 < u.re → 0 < (A^[j] u).re := by
    intro j u hu
    induction j with
    | zero => exact hu
    | succ j ih => rw [Function.iterate_succ_apply', hAre]; positivity
  have hA1 : A u₀ = Γ 1 := by
    simp only [hA]; rw [← hm, mul_div_cancel_left₀ _ hq0]
  have hstep : ∀ u, 0 < u.re → orbit c M (ray c 1 (A u)) = ray c 1 u := by
    intro u hu
    rw [ray_iterate hc h1n (by rw [hAre]; positivity), one_pow, hray1, hray1]
    congr 1
    rw [show (2 : ℂ) ^ M * A u = u + m * (2 * π * Complex.I) by
      simp only [hA]; rw [mul_div_cancel₀ _ hq0], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have hraycont : ∀ j, Continuous fun t => ray c 1 (A^[j] (Γ t)) := by
    intro j
    refine (ray_differentiableOn hc h1n).continuousOn.comp_continuous
      ((hAc.iterate j).comp Γ.continuous) fun t => hAjre j _ (hΓre t)
  have hmain : ∀ j t, ray c 1 (A^[j] (Γ t)) = G^[j] (γ t) := by
    intro j
    induction j with
    | zero => intro t; exact hbase t
    | succ j ih =>
      have hGbas : ∀ t, G^[j + 1] (γ t) ∈ Metric.ball y R ∧ orbit c M (G^[j + 1] (γ t)) = G^[j] (γ t) := by
        intro t
        have h1 : G^[j] (γ t) ∈ Metric.ball y R := by
          rw [hGj]; exact ((hgj _).2 _ (hγR t)).1
        rw [Function.iterate_succ_apply']
        exact ⟨((hgj k).2 _ h1).1, ((hgj k).2 _ h1).2.2⟩
      have hraybas : ∀ i t, ray c 1 (A^[i] (Γ t)) ∈ basin c := fun i t => by
        change 0 < escape c _
        rw [escape_ray hc h1n (hAjre i _ (hΓre t))]; exact hAjre i _ (hΓre t)
      have h2 : ∀ t, orbit c M (ray c 1 (A^[j + 1] (Γ t))) = G^[j] (γ t) := fun t => by
        rw [Function.iterate_succ_apply', hstep _ (hAjre j _ (hΓre t)), ih t]
      refine lift_unique hc M (hraycont (j + 1)) ?_ (hraybas (j + 1)) (fun t => ?_)
        (fun t => by rw [h2, (hGbas t).2]) ?_
      · rw [hGj]
        exact (hgj _).1.comp_continuous γ.continuous hγR
      · change 0 < escape c _
        have h3 : 0 < escape c (G^[j] (γ t)) := by rw [← ih t]; exact hraybas j t
        rw [← (hGbas t).2, escape_iterate] at h3
        exact pos_of_mul_pos_right h3 (by positivity)
      · rw [Function.iterate_succ_apply, hΓ0, hA1, ih 1, γ.target, γ.source,
          Function.iterate_succ_apply]
  -- the angle of the ray
  have h2M : (2 : ℝ) ≤ 2 ^ M := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ M := pow_le_pow_right₀ one_le_two hM0
  set τ : ℝ := m * (2 * π) / (2 ^ M - 1) with hτ
  have hτ1 : (2 : ℝ) ^ M * τ = τ + m * (2 * π) := by
    rw [hτ]; have : (2 : ℝ) ^ M - 1 ≠ 0 := by linarith
    field_simp; ring
  have hτ2 : q * (τ * Complex.I) = τ * Complex.I + m * (2 * π * Complex.I) := by
    have : ((2 : ℂ) ^ M) * τ = τ + m * (2 * π) := by exact_mod_cast hτ1
    rw [hq]; linear_combination Complex.I * this
  set e := Complex.exp (τ * Complex.I) with he
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I τ
  have hper : e ^ 2 ^ M = e := by
    rw [he, ← Complex.exp_nat_mul]
    have : ((2 ^ M : ℕ) : ℂ) * (τ * Complex.I) = τ * Complex.I + m * (2 * π * Complex.I) := by
      rw [← hτ2, hq]; push_cast; rfl
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hAj : ∀ j u, A^[j] u = τ * Complex.I + (u - τ * Complex.I) / q ^ j := by
    intro j u
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [hA]
      rw [pow_succ, ← div_div, div_eq_iff hq0, add_mul, div_mul_cancel₀ _ hq0]
      linear_combination (-1 : ℂ) * hτ2
  obtain ⟨y', -, -, hy'⟩ := ray_lands hc hen hM0 hper
  set ζ : ℕ → ℂ := fun j => (u₀ - τ * Complex.I) / q ^ j with hζ
  have hrayζ : ∀ j, ray c e (ζ j) = G^[j] x := by
    intro j
    have h1 := hmain j 0
    rw [hΓ0, γ.source, hAj, hray1, Complex.exp_add, mul_comm] at h1
    exact h1
  have hlim1 : Tendsto (fun j => ray c e (ζ j)) atTop (𝓝 y) := by
    simp only [hrayζ]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ j, ‖G^[j] x - y‖ ≤ ‖x - y‖ / 4 ^ j := by
      intro j
      rw [hGj]
      refine ((hgj _).2 x hxR).2.1.trans ?_
      gcongr
      · norm_num
      · exact Nat.le_mul_of_pos_left j hk
    exact squeeze_zero (fun _ => norm_nonneg _) hb
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  set ρ := u₀.re with hρ
  have hρ0 : 0 < ρ := by have := hΓre 0; rwa [hΓ0] at this
  set s : ℕ → ℝ := fun j => ρ / (2 ^ M) ^ j with hs
  have hs0 : ∀ j, 0 < s j := fun j => by simp only [hs]; positivity
  have hsl : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  have hqj : ∀ j, q ^ j = (((2 ^ M) ^ j : ℝ) : ℂ) := fun j => by rw [hq]; push_cast; rfl
  have hζre : ∀ j, (ζ j).re = s j := fun j => by
    simp only [hζ, hs]
    rw [hqj, Complex.div_ofReal_re, Complex.sub_re]
    simp [hρ]
  obtain ⟨K, hK⟩ := exists_nat_ge (10 * |u₀.im - τ| / ρ)
  have hlim2 : Tendsto (fun j => ray c e (ζ j) - ray c e (s j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X, hX0, hX⟩ := ray_osc_chain hc hen (K + 1) (Nat.succ_pos K) hε
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hsl.eventually (gt_mem_nhds hX0))
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_zero_right]
    refine hX (s j) (s j) (ζ j) (hs0 j) (by rw [Complex.ofReal_re]) (hζre j).ge
      (by rw [Complex.ofReal_re]; exact hJ j hj) (by rw [hζre]; exact hJ j hj) ?_
    have h1 : ζ j - s j = (((u₀.im - τ) / (2 ^ M) ^ j : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.sub_re, hζre, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; simp
      · simp only [hζ]
        rw [Complex.sub_im, hqj, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
          Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, Complex.ofReal_im]
        ring
    rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < (2 ^ M) ^ j by positivity)]
    rw [div_le_iff₀ hρ0] at hK
    simp only [hs]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have h2 : ((K : ℝ) + 1) * (ρ / (2 ^ M) ^ j / 10) * (2 ^ M) ^ j = (K + 1) * ρ / 10 := by
      field_simp
    rw [h2]; nlinarith
  have hlim3 : Tendsto (fun j => ray c e (s j)) atTop (𝓝 y') :=
    hy'.comp (tendsto_nhdsWithin_iff.2 ⟨hsl, Eventually.of_forall hs0⟩)
  have hyy : y = y' := by
    have := hlim2.add hlim3
    simp only [sub_add_cancel, zero_add] at this
    exact tendsto_nhds_unique hlim1 this
  refine ⟨e, N * k, Nat.mul_pos hN0 hk, hen, ?_, by rw [hyy]; exact hy'⟩
  rw [← mul_assoc]; exact hper

end RepellingLanding
