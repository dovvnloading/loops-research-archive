import JuliaExterior
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Periodic rays land

Let `c` be a parameter of the Mandelbrot set.  The ray in the direction `e` is
`s ↦ psi c (exp s * e)` for `s > 0`; it is periodic if `e ^ 2 ^ n = e`.

1. `ray_osc`: over distances comparable to the height, a ray moves arbitrarily little once the
   height is small.  A point of the filled Julia set is close, the difference has no zero, and a
   bounded function without zeros that is small at a point is small nearby.
2. `ray_lands`: so every accumulation point of a periodic ray is a fixed point of the `n`-th
   iterate.  Those are isolated, so there is only one, and the ray lands there.
3. `one_le_multiplier`: the landing point is not attracting.
4. `multiplier_eq_one`: if the multiplier there has modulus one, it is one.  Otherwise the
   logarithm of the ray, seen from the landing point, would drift at a constant speed along the
   imaginary axis, and an area estimate (`length_area`) leaves no room for that.
-/

open Set Filter Topology MeasureTheory QuadraticEscape

namespace RayLanding

open MandelbrotConnected MandelbrotExterior JuliaExterior

section

/-! ### A length-area inequality -/

theorem abs_det_of_deriv (d : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det| = ‖d‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  rw [h, abs_of_nonneg (by positivity)]

/-- The measure `|dz|² / |z|²` of the image of an injective holomorphic map. -/
theorem lintegral_image_inv_sq {f f' : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hinj : InjOn f s) :
    ∫⁻ z in f '' s, ENNReal.ofReal (1 / ‖z‖ ^ 2) =
      ∫⁻ z in s, ENNReal.ofReal (‖f' z / f z‖ ^ 2) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun z hz => ((hf z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hs fun z _ => ?_
  rw [abs_det_of_deriv, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [norm_div, div_pow]; ring

theorem volume_reProdIm (s t : Set ℝ) :
    volume (s ×ℂ t) = volume s * volume t := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv (s ×ˢ t)
  have e : Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) = s ×ℂ t := by
    ext z; simp [Complex.mem_reProdIm, Complex.measurableEquivRealProd_apply]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]

/-- The measure `|dz|² / |z|²` of an annulus is at most `2π` times the logarithm of the ratio of
its radii. -/
theorem lintegral_annulus_le {T : Set ℂ} {m M : ℝ} (hm : 0 < m)
    (hT : ∀ z ∈ T, m ≤ ‖z‖ ∧ ‖z‖ ≤ M) :
    ∫⁻ z in T, ENNReal.ofReal (1 / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * (Real.log M - Real.log m)) := by
  set R : Set ℂ := Icc (Real.log m) (Real.log M) ×ℂ Ioc (-Real.pi) Real.pi with hR
  have hRm : MeasurableSet R :=
    (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Ioc)
  have hinj : InjOn Complex.exp R := by
    intro a ha b hb h
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi ha.2.1 ha.2.2 hb.2.1 hb.2.2 h
  have hsub : T ⊆ Complex.exp '' R := by
    intro z hz
    obtain ⟨h1, h2⟩ := hT z hz
    have h3 : 0 < ‖z‖ := hm.trans_le h1
    refine ⟨Complex.log z, ⟨⟨?_, ?_⟩, ?_⟩, Complex.exp_log (norm_pos_iff.1 h3)⟩
    · rw [Complex.log_re]; exact Real.log_le_log hm h1
    · rw [Complex.log_re]; exact Real.log_le_log h3 h2
    · rw [mem_preimage, Complex.log_im]
      exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  calc ∫⁻ z in T, ENNReal.ofReal (1 / ‖z‖ ^ 2)
      ≤ ∫⁻ z in Complex.exp '' R, ENNReal.ofReal (1 / ‖z‖ ^ 2) := lintegral_mono_set hsub
    _ = ∫⁻ z in R, ENNReal.ofReal (‖Complex.exp z / Complex.exp z‖ ^ 2) :=
        lintegral_image_inv_sq hRm (fun z _ => Complex.hasDerivAt_exp z) hinj
    _ = volume R := by simp
    _ = _ := by
      rw [volume_reProdIm, Real.volume_Icc, Real.volume_Ioc, mul_comm,
        ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
      congr 1; ring

/-- **Length-area inequality.**  Let `H` be holomorphic near the rectangle `[a, b] × [0, 1]`,
with `exp ∘ H` injective on it and `m ≤ ‖exp ∘ H‖ ≤ M`.  If `H` moves by at least `D` along every
horizontal side-to-side segment, then `D² / (b - a) ≤ 2π log (M / m)`. -/
theorem length_area {H H' : ℂ → ℂ} {a b D m M : ℝ} (hab : a < b) (hD : 0 ≤ D) (hm : 0 < m)
    (hH : ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, HasDerivAt H (H' z) z)
    (hH' : ContinuousOn H' (Icc a b ×ℂ Icc (0 : ℝ) 1))
    (hinj : InjOn (fun z => Complex.exp (H z)) (Icc a b ×ℂ Icc (0 : ℝ) 1))
    (hbd : ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, m ≤ ‖Complex.exp (H z)‖ ∧ ‖Complex.exp (H z)‖ ≤ M)
    (hmove : ∀ v ∈ Icc (0 : ℝ) 1, D ≤ ‖H (b + v * Complex.I) - H (a + v * Complex.I)‖) :
    D ^ 2 / (b - a) ≤ 2 * Real.pi * (Real.log M - Real.log m) := by
  set S := Icc a b ×ℂ Icc (0 : ℝ) 1 with hS
  have hSm : MeasurableSet S :=
    (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Icc)
  have hL : 0 < b - a := sub_pos.2 hab
  have hmem : ∀ x ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1, (x : ℂ) + v * Complex.I ∈ S := by
    intro x hx v hv
    rw [hS, Complex.mem_reProdIm]
    simpa using ⟨hx, hv⟩
  -- upper bound
  have hup : ∫⁻ z in S, ENNReal.ofReal (‖H' z‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * (Real.log M - Real.log m)) := by
    have h1 := lintegral_image_inv_sq (f := fun z => Complex.exp (H z))
      (f' := fun z => Complex.exp (H z) * H' z) hSm (fun z hz => (hH z hz).cexp) hinj
    have h2 := lintegral_annulus_le (T := (fun z => Complex.exp (H z)) '' S) hm (M := M)
      (by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz)
    rw [h1] at h2
    refine le_trans (le_of_eq ?_) h2
    refine setLIntegral_congr_fun hSm fun z _ => ?_
    simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  -- lower bound on each segment
  have hseg : ∀ v ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (D ^ 2 / (b - a)) ≤
      ∫⁻ x in Icc a b, ENNReal.ofReal (‖H' (x + v * Complex.I)‖ ^ 2) := by
    intro v hv
    have hc : ContinuousOn (fun x : ℝ => H' (x + v * Complex.I)) (Icc a b) :=
      hH'.comp (by fun_prop) fun x hx => hmem x hx v hv
    have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => H (x + v * Complex.I))
        (H' (x + v * Complex.I)) x := by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + v * Complex.I) 1 x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
      have h2 := HasDerivAt.comp_of_eq x (hH _ (hmem x hx v hv)) h1 rfl
      rw [mul_one] at h2
      exact h2
    have hc' : ContinuousOn (fun x : ℝ => H' (x + v * Complex.I)) (uIcc a b) := by
      rwa [uIcc_of_le hab.le]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc'.intervalIntegrable
    have h2 : D ≤ ∫ x in a..b, ‖H' (x + v * Complex.I)‖ := by
      refine (hmove v hv).trans ?_
      rw [← h1]
      exact intervalIntegral.norm_integral_le_integral_norm hab.le
    have hi1 : IntervalIntegrable (fun x : ℝ => ‖H' (x + v * Complex.I)‖) volume a b :=
      hc'.norm.intervalIntegrable
    have hi2 : IntervalIntegrable (fun x : ℝ => ‖H' (x + v * Complex.I)‖ ^ 2) volume a b :=
      (hc'.norm.pow 2).intervalIntegrable
    have h3 : D ^ 2 / (b - a) ≤ ∫ x in a..b, ‖H' (x + v * Complex.I)‖ ^ 2 := by
      set k := D / (b - a) with hk
      have h4 : ∫ x in a..b, (2 * k * ‖H' (x + v * Complex.I)‖ - k ^ 2) ≤
          ∫ x in a..b, ‖H' (x + v * Complex.I)‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hab.le
          ((hi1.const_mul _).sub intervalIntegrable_const) hi2 fun x _ => ?_
        nlinarith [sq_nonneg (‖H' (x + v * Complex.I)‖ - k)]
      rw [intervalIntegral.integral_sub (hi1.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h4
      have hk0 : 0 ≤ k := by positivity
      have h5 : 2 * k * D ≤ 2 * k * ∫ x in a..b, ‖H' (x + v * Complex.I)‖ := by gcongr
      have h6 : 2 * k * D - (b - a) * k ^ 2 = D ^ 2 / (b - a) := by
        rw [hk]; field_simp; ring
      linarith
    calc ENNReal.ofReal (D ^ 2 / (b - a))
        ≤ ENNReal.ofReal (∫ x in a..b, ‖H' (x + v * Complex.I)‖ ^ 2) := ENNReal.ofReal_le_ofReal h3
      _ = ∫⁻ x in Ioc a b, ENNReal.ofReal (‖H' (x + v * Complex.I)‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le hab.le]
          exact ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hi2)
            (Eventually.of_forall fun _ => by positivity)
      _ ≤ _ := lintegral_mono_set Ioc_subset_Icc_self
  -- Fubini
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (‖H' z‖ ^ 2)) (volume.restrict S) :=
    ((hH'.norm.pow 2).aemeasurable hSm).ennreal_ofReal
  have hfub : ∫⁻ z in S, ENNReal.ofReal (‖H' z‖ ^ 2) =
      ∫⁻ v in Icc (0 : ℝ) 1, ∫⁻ x in Icc a b, ENNReal.ofReal (‖H' (x + v * Complex.I)‖ ^ 2) := by
    have e1 : Complex.measurableEquivRealProd.symm ⁻¹' S = Icc a b ×ˢ Icc (0 : ℝ) 1 := by
      ext p
      rw [mem_preimage, Complex.measurableEquivRealProd_symm_apply]
      exact Iff.rfl
    have h1 := (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z => ENNReal.ofReal (‖H' z‖ ^ 2)) S
    rw [e1] at h1
    rw [← h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod_symm]
    · refine lintegral_congr fun v => lintegral_congr fun x => ?_
      have e2 : Complex.measurableEquivRealProd.symm (x, v) = (x : ℂ) + v * Complex.I := by
        rw [Complex.measurableEquivRealProd_symm_apply]
        apply Complex.ext <;> simp
      rw [e2]
    · have h2 := (Complex.volume_preserving_equiv_real_prod.symm).restrict_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding S
      rw [e1, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
      exact hmeas.comp_quasiMeasurePreserving h2.quasiMeasurePreserving
  have hlow : ENNReal.ofReal (D ^ 2 / (b - a)) ≤ ∫⁻ z in S, ENNReal.ofReal (‖H' z‖ ^ 2) := by
    rw [hfub]
    calc ENNReal.ofReal (D ^ 2 / (b - a))
        = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (D ^ 2 / (b - a)) := by simp
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hseg
  have hfin := hlow.trans hup
  have hpos : 0 ≤ 2 * Real.pi * (Real.log M - Real.log m) := by
    obtain ⟨h1, h2⟩ := hbd _ (hmem a ⟨le_rfl, hab.le⟩ 0 ⟨le_rfl, zero_le_one⟩)
    have := Real.log_le_log hm (h1.trans h2)
    have := Real.pi_pos
    have h3 : 0 ≤ Real.log M - Real.log m := by linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hpos).1 hfin

end

section

/-! ### Nonvanishing functions -/

/-- A holomorphic function without zeros on a convex open set has a holomorphic logarithm. -/
theorem exists_log_of_convex {U : Set ℂ} (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ z ∈ U, Complex.exp (h z) = f z := by
  have hsc : IsSimplyConnected U := by
    have := hU.contractibleSpace hne
    change SimplyConnectedSpace U
    infer_instance
  obtain ⟨h, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hUo hf.continuousOn
    (by rintro ⟨z, hz, h⟩; exact h0 z hz h)
  refine ⟨h, fun z hz => ?_, fun z hz => h2 hz⟩
  have hmem := hUo.mem_nhds hz
  refine (differentiableAt_of_exp (h1.continuousAt hmem) (hf.differentiableAt hmem) ?_).differentiableWithinAt
  filter_upwards [hmem] with y hy using h2 hy

/-- A bounded holomorphic function without zeros that is small at the center of a disc is small
on a smaller disc. -/
theorem norm_sq_le_of_nonvanishing {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R)) (h0 : ∀ z ∈ Metric.ball z₀ R, f z ≠ 0)
    (hM : ∀ z ∈ Metric.ball z₀ R, ‖f z‖ ≤ M) {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 5) :
    ‖f z‖ ^ 2 ≤ M * ‖f z₀‖ := by
  have hc : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hzR : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  obtain ⟨h, h1, h2⟩ := exists_log_of_convex (convex_ball z₀ R) Metric.isOpen_ball ⟨z₀, hc⟩ hf h0
  have hre : ∀ y ∈ Metric.ball z₀ R, (h y).re = Real.log ‖f y‖ := by
    intro y hy
    rw [← h2 y hy, Complex.norm_exp, Real.log_exp]
  have hpos : ∀ y ∈ Metric.ball z₀ R, 0 < ‖f y‖ := fun y hy => norm_pos_iff.2 (h0 y hy)
  have hM0 : 0 < M := (hpos _ hc).trans_le (hM _ hc)
  rcases (hM _ hc).eq_or_lt with heq | hlt
  · rw [heq, sq]
    exact mul_le_mul (hM _ hzR) (hM _ hzR) (norm_nonneg _) hM0.le
  set K := Real.log M - Real.log ‖f z₀‖ with hK
  have hK0 : 0 < K := sub_pos.2 (Real.log_lt_log (hpos _ hc) hlt)
  have hmaps : ∀ x ∈ Metric.ball (0 : ℂ) R, z₀ + x ∈ Metric.ball z₀ R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.1 hx
  have hbc := Complex.borelCaratheodory_zero (f := fun x => h (z₀ + x) - h z₀) (M := K) (R := R)
    (z := z - z₀) hK0
    (((h1.comp (by fun_prop) hmaps)).sub_const _) ?_ hR
    (by rw [mem_ball_zero_iff]; linarith) (by simp)
  · rw [add_sub_cancel] at hbc
    have h3 : 2 * K * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ K / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 := (Complex.re_le_norm (h z - h z₀)).trans (hbc.trans h3)
    rw [Complex.sub_re, hre z hzR, hre _ hc] at h4
    have h5 : Real.log (‖f z‖ ^ 2) ≤ Real.log (M * ‖f z₀‖) := by
      rw [Real.log_pow, Real.log_mul hM0.ne' (hpos _ hc).ne']
      push_cast; linarith
    exact (Real.log_le_log_iff (pow_pos (hpos _ hzR) 2) (mul_pos hM0 (hpos _ hc))).1 h5
  · intro x hx
    have h3 := hmaps x hx
    change (h (z₀ + x) - h z₀).re ≤ K
    rw [Complex.sub_re, hre _ h3, hre _ hc, hK]
    have := Real.log_le_log (hpos _ h3) (hM _ h3)
    linarith

/-! ### Rays as functions on the right half plane -/

/-- The ray in the direction `e`, extended to the right half plane: the escape rate of the
value at `ζ` is the real part of `ζ`. -/
noncomputable def ray (c e : ℂ) (ζ : ℂ) : ℂ := psi c (Complex.exp ζ * e)

theorem norm_exp_mul {e : ℂ} (he : ‖e‖ = 1) (ζ : ℂ) : ‖Complex.exp ζ * e‖ = Real.exp ζ.re := by
  rw [norm_mul, he, mul_one, Complex.norm_exp]

theorem one_lt_exp_mul {e : ℂ} (he : ‖e‖ = 1) {ζ : ℂ} (hζ : 0 < ζ.re) :
    1 < ‖Complex.exp ζ * e‖ := by
  rw [norm_exp_mul he]; exact Real.one_lt_exp_iff.2 hζ

section

variable {c e : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1)
include hc he

theorem escape_ray {ζ : ℂ} (hζ : 0 < ζ.re) : escape c (ray c e ζ) = ζ.re := by
  rw [ray, escape_psi hc (one_lt_exp_mul he hζ), norm_exp_mul he, Real.log_exp]

theorem ray_differentiableOn : DifferentiableOn ℂ (ray c e) {ζ | 0 < ζ.re} :=
  (psi_differentiableOn hc).comp (Complex.differentiable_exp.mul_const e).differentiableOn
    fun _ hζ => one_lt_exp_mul he hζ

theorem ray_iterate {ζ : ℂ} (hζ : 0 < ζ.re) (n : ℕ) :
    orbit c n (ray c e ζ) = ray c (e ^ 2 ^ n) (2 ^ n * ζ) := by
  rw [ray, ray, ← psi_iterate hc (one_lt_exp_mul he hζ), mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rfl

theorem ray_injOn : InjOn (ray c e) {ζ | 0 < ζ.re ∧ -Real.pi < ζ.im ∧ ζ.im ≤ Real.pi} := by
  rintro a ⟨ha, ha1, ha2⟩ b ⟨hb, hb1, hb2⟩ h
  have h1 := psi_injOn hc (one_lt_exp_mul he ha) (one_lt_exp_mul he hb) h
  have he0 : e ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi ha1 ha2 hb1 hb2 (mul_right_cancel₀ he0 h1)

omit he in
/-- Points of low escape rate are close to points that do not escape. -/
theorem exists_near_filled {δ : ℝ} (hδ : 0 < δ) : ∃ x > 0, ∀ z, escape c z ≤ x →
    ∃ y, escape c y = 0 ∧ ‖z - y‖ < δ := by
  set F : Set ℂ := {z | escape c z ≤ 1} \ Metric.thickening δ {y | escape c y = 0} with hF
  have hcont := continuous_escape_right c
  have hbd : Bornology.IsBounded {z | escape c z ≤ 1} := by
    rw [Bornology.isBounded_def]
    filter_upwards [eventually_level (bounded_norm hc) 1] with z hz h
    exact absurd hz (not_lt.2 h)
  have hFc : IsCompact F := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le hcont continuous_const).sdiff Metric.isOpen_thickening) (hbd.subset sdiff_subset)
  have hpos : ∀ z ∈ F, 0 < escape c z := by
    intro z hz
    refine lt_of_le_of_ne (escape_nonneg c z) fun h => hz.2 ?_
    exact Metric.self_subset_thickening hδ _ h.symm
  obtain ⟨x, hx0, hx⟩ : ∃ x > 0, ∀ z ∈ F, x < escape c z := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hFc.exists_isMinOn h hcont.continuousOn
      exact ⟨escape c z / 2, half_pos (hpos z hz), fun y hy =>
        (half_lt_self (hpos z hz)).trans_le (hmin hy)⟩
  refine ⟨min x 1, lt_min hx0 one_pos, fun z hz => ?_⟩
  have h1 : z ∉ F := fun h => absurd (hx z h) (not_lt.2 (hz.trans (min_le_left _ _)))
  have h2 : z ∈ Metric.thickening δ {y | escape c y = 0} := by
    by_contra h
    exact h1 ⟨hz.trans (min_le_right _ _), h⟩
  obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.1 h2
  exact ⟨y, hy, by rwa [← dist_eq_norm]⟩

/-- Close to the filled Julia set a ray moves little over distances comparable to the height,
uniformly. -/
theorem ray_osc {ε : ℝ} (hε : 0 < ε) : ∃ x > 0, ∀ ζ ζ' : ℂ, 0 < ζ.re → ζ.re < x →
    ‖ζ' - ζ‖ ≤ ζ.re / 10 → ‖ray c e ζ' - ray c e ζ‖ < ε := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, escape c z ≤ 2 → ‖z‖ ≤ B := by
    have hbd : Bornology.IsBounded {z | escape c z ≤ 2} := by
      rw [Bornology.isBounded_def]
      filter_upwards [eventually_level (bounded_norm hc) 2] with z hz h
      exact absurd hz (not_lt.2 h)
    obtain ⟨B, hB⟩ := hbd.exists_norm_le
    exact ⟨B, fun z hz => hB z hz⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by rw [bounded_escape hc]; norm_num))
  set δ := min (ε / 2) (ε ^ 2 / (4 * (2 * B + 1) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨x, hx0, hx⟩ := exists_near_filled hc hδ0
  refine ⟨min x 1, lt_min hx0 one_pos, fun ζ ζ' h1 h2 h3 => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hx (ray c e ζ) (by
    rw [escape_ray hc he h1]; exact (h2.trans_le (min_le_left _ _)).le)
  have h2' : ζ.re < 1 := h2.trans_le (min_le_right _ _)
  have hball : ∀ w ∈ Metric.ball ζ (ζ.re / 2), 0 < w.re ∧ w.re ≤ 2 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := abs_le.1 (Complex.abs_re_le_norm (w - ζ))
    rw [Complex.sub_re] at this
    constructor <;> linarith [this.1, this.2]
  have h4 := norm_sq_le_of_nonvanishing (f := fun w => ray c e w - y) (z₀ := ζ) (R := ζ.re / 2)
    (M := 2 * B + 1) (z := ζ') (by linarith)
    (((ray_differentiableOn hc he).mono fun w hw => (hball w hw).1).sub_const _)
    (fun w hw => sub_ne_zero.2 (psi_not_mem hc (one_lt_exp_mul he (hball w hw).1) hy1)) ?_
    (by linarith)
  · have h5 : ‖ray c e ζ' - y‖ < ε / 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h4.trans_lt ?_)
      have k1 : ‖ray c e ζ - y‖ < ε ^ 2 / (4 * (2 * B + 1) + 1) := hy2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at k1
      have := norm_nonneg (ray c e ζ - y)
      nlinarith
    have h6 := hy2.trans_le (min_le_left _ _)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (ray c e ζ') y (ray c e ζ)
    rw [norm_sub_rev y] at h7
    linarith
  · intro w hw
    have k1 := hB (ray c e w) (by rw [escape_ray hc he (hball w hw).1]; exact (hball w hw).2)
    have k2 := hB y (by rw [hy1]; norm_num)
    have := norm_sub_le (ray c e w) y
    linarith

/-- The same over any fixed multiple of the height. -/
theorem ray_osc_chain (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) : ∃ x > 0, ∀ (m : ℝ) (ζ ζ' : ℂ),
    0 < m → m ≤ ζ.re → m ≤ ζ'.re → ζ.re < x → ζ'.re < x → ‖ζ' - ζ‖ ≤ k * (m / 10) →
    ‖ray c e ζ' - ray c e ζ‖ < ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨x, hx0, hx⟩ := ray_osc hc he (div_pos hε hk0)
  refine ⟨x, hx0, fun m ζ ζ' hm h1 h2 h3 h4 h5 => ?_⟩
  set p : ℕ → ℂ := fun i => ζ + ((i / k : ℝ) : ℂ) * (ζ' - ζ) with hp
  have hstep : ∀ i < k, ‖ray c e (p (i + 1)) - ray c e (p i)‖ < ε / k := by
    intro i hi
    have ht0 : (0 : ℝ) ≤ i / k := by positivity
    have ht1 : (i / k : ℝ) ≤ 1 := by
      rw [div_le_one hk0]; exact_mod_cast hi.le
    have hre : (p i).re = (1 - i / k) * ζ.re + i / k * ζ'.re := by
      simp only [hp, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]; ring
    have h6 : m ≤ (p i).re := by rw [hre]; nlinarith
    have h7 : (p i).re < x := by
      rw [hre]
      rcases ht1.eq_or_lt with h | h
      · rw [h]; linarith
      · nlinarith
    refine hx (p i) (p (i + 1)) (hm.trans_le h6) h7 ?_
    have h8 : p (i + 1) - p i = ((1 / k : ℝ) : ℂ) * (ζ' - ζ) := by
      simp only [hp]; push_cast; field_simp; ring
    rw [h8, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 1 / k * ‖ζ' - ζ‖ ≤ 1 / k * (k * (m / 10)) := by gcongr
      _ = m / 10 := by field_simp
      _ ≤ _ := by linarith
  have hsum : ∀ i ≤ k, 0 < i → ‖ray c e (p i) - ray c e (p 0)‖ < i * (ε / k) := by
    intro i
    induction i with
    | zero => intro _ h; exact absurd h (lt_irrefl _)
    | succ i ih =>
      intro hi _
      have h6 := hstep i (by omega)
      have h7 := norm_sub_le_norm_sub_add_norm_sub (ray c e (p (i + 1))) (ray c e (p i))
        (ray c e (p 0))
      push_cast
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using h6
      · have h8 := ih (by omega) hi0
        linarith
  have h9 := hsum k le_rfl hk
  have e1 : p k = ζ' := by
    simp only [hp]
    rw [div_self hk0.ne']
    simp
  have e0 : p 0 = ζ := by simp [hp]
  rw [e1, e0] at h9
  calc _ < k * (ε / k) := h9
    _ = ε := by field_simp

end

end

section

/-- Fixed points of an iterate are isolated. -/
theorem isolated_fixed {c : ℂ} (hc : ‖c‖ ≤ 3) {n : ℕ} (hn : 0 < n) (y : ℂ) :
    ∀ᶠ z in 𝓝[≠] y, orbit c n z ≠ z := by
  have han : AnalyticOnNhd ℂ (fun z => orbit c n z - z) univ := fun z _ =>
    ((differentiable_orbit c n).sub differentiable_id).analyticAt z
  rcases (han y (mem_univ y)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h1 := han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
      isPreconnected_univ (mem_univ y) h
    have h2 : orbit c n 6 - 6 = 0 := h1 (mem_univ 6)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    have h3 := (norm_orbit_lower hc (by rw [h6]; norm_num : 3 ≤ ‖(6 : ℂ)‖) (m + 1)).1
    rw [sub_eq_zero.1 h2, h6] at h3
    have h4 : (2 / 3 * 6 : ℝ) ^ 2 ≤ (2 / 3 * 6) ^ 2 ^ (m + 1) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h3 h4
    linarith
  · exact h.mono fun z hz h' => hz (sub_eq_zero.2 h')

section

variable {c e : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n) (hper : e ^ 2 ^ n = e)
include hc he

/-- Moving down by the factor `2 ^ n` moves the ray little. -/
theorem ray_step_tendsto (n : ℕ) :
    Tendsto (fun s : ℝ => ray c e ((s / 2 ^ n : ℝ) : ℂ) - ray c e s) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨x, hx0, hx⟩ := ray_osc_chain hc he (10 * 2 ^ n) (by positivity) hε
  filter_upwards [Ioo_mem_nhdsGT hx0] with s hs
  have h3 : s / 2 ^ n ≤ s := div_le_self hs.1.le (one_le_pow₀ (by norm_num))
  rw [dist_zero_right]
  refine hx (s / 2 ^ n) s ((s / 2 ^ n : ℝ) : ℂ) (div_pos hs.1 h2)
    (by rw [Complex.ofReal_re]; exact h3) (by rw [Complex.ofReal_re])
    (by rw [Complex.ofReal_re]; exact hs.2) (by rw [Complex.ofReal_re]; exact h3.trans_lt hs.2) ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith)]
  push_cast
  have : 0 < s / 2 ^ n := div_pos hs.1 h2
  calc s - s / 2 ^ n ≤ s := by linarith
    _ = _ := by field_simp

include hper

theorem ray_periodic {ζ : ℂ} (hζ : 0 < ζ.re) :
    orbit c n (ray c e ζ) = ray c e (2 ^ n * ζ) := by
  rw [ray_iterate hc he hζ, hper]

theorem ray_periodic_div {s : ℝ} (hs : 0 < s) :
    orbit c n (ray c e ((s / 2 ^ n : ℝ) : ℂ)) = ray c e s := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [ray_periodic hc he hper (by rw [Complex.ofReal_re]; exact div_pos hs h2)]
  congr 1
  push_cast
  field_simp

/-- Every accumulation point of a periodic ray is a fixed point of the iterate. -/
theorem cluster_fixed {y : ℂ} (hy : MapClusterPt y (𝓝[>] (0 : ℝ)) fun s : ℝ => ray c e s) :
    orbit c n y = y := by
  obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
  have h1 : Tendsto (fun s : ℝ => ray c e ((s / 2 ^ n : ℝ) : ℂ)) U (𝓝 y) := by
    have := ((ray_step_tendsto hc he n).mono_left hU).add hUy
    simpa using this
  have h2 := ((differentiable_orbit c n).continuous.tendsto y).comp h1
  refine tendsto_nhds_unique h2 (hUy.congr' ?_)
  filter_upwards [hU self_mem_nhdsWithin] with s hs using (ray_periodic_div hc he hper hs).symm

include hn

/-- **Periodic rays land**, at a fixed point of the iterate that does not escape. -/
theorem ray_lands : ∃ y : ℂ, orbit c n y = y ∧ escape c y = 0 ∧
    Tendsto (fun s : ℝ => ray c e s) (𝓝[>] 0) (𝓝 y) := by
  have hesc : ∀ᶠ s : ℝ in 𝓝[>] 0, escape c (ray c e s) = s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using escape_ray hc he (ζ := s) (by simpa using hs)
  have hbd : Bornology.IsBounded {z | escape c z ≤ 1} := by
    rw [Bornology.isBounded_def]
    filter_upwards [eventually_level (bounded_norm hc) 1] with z hz h
    exact absurd hz (not_lt.2 h)
  have hcomp : IsCompact {z | escape c z ≤ 1} := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_escape_right c) continuous_const) hbd
  have hin : ∀ᶠ s : ℝ in 𝓝[>] 0, ray c e s ∈ {z | escape c z ≤ 1} := by
    filter_upwards [hesc, Ioo_mem_nhdsGT one_pos] with s h1 h2
    rw [h1]; exact h2.2.le
  obtain ⟨y, -, hy⟩ := hcomp.exists_mapClusterPt_of_frequently hin.frequently
  have hfix := cluster_fixed hc he hper hy
  have hK : ∀ y', Tendsto (fun s : ℝ => ray c e s) (𝓝[>] 0) (𝓝 y') → escape c y' = 0 := by
    intro y' h
    have h1 := ((continuous_escape_right c).tendsto y').comp h
    have h2 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' (hesc.mono fun s hs => hs.symm))
  suffices h : Tendsto (fun s : ℝ => ray c e s) (𝓝[>] 0) (𝓝 y) from ⟨y, hfix, hK y h, h⟩
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.mem_nhdsWithin_iff.1 (isolated_fixed (bounded_norm hc) hn y)
  rw [Metric.tendsto_nhds]
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hfr⟩ := hcon
  set r := min ε ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε ρ; linarith
  have hrρ : r < ρ := by have := min_le_right ε ρ; linarith
  -- the ray crosses the circle of radius `r` again and again
  have hcross : ∃ᶠ s : ℝ in 𝓝[>] 0, ray c e s ∈ Metric.sphere y r := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨x, hx0, hx⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    have hIoo := Ioo_mem_nhdsGT (show (0 : ℝ) < x from hx0)
    obtain ⟨a, ha1, ha2⟩ := (hfr.and_eventually hIoo).exists
    obtain ⟨b, hb1, hb2⟩ := ((mapClusterPt_iff_frequently.1 hy _
      (Metric.ball_mem_nhds y hr0)).and_eventually hIoo).exists
    have hsub : uIcc a b ⊆ Ioo 0 x := by
      intro t ht
      have := (convex_Ioo (0 : ℝ) x).ordConnected.uIcc_subset ha2 hb2 ht
      exact this
    have hcont : ContinuousOn (fun s : ℝ => dist (ray c e s) y) (uIcc a b) := by
      refine (continuous_id.dist continuous_const).comp_continuousOn (f := fun s : ℝ => ray c e s) ?_
      refine (ray_differentiableOn hc he).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun t ht => ?_
      simpa using (hsub ht).1
    have hmem : r ∈ uIcc (dist (ray c e a) y) (dist (ray c e b) y) := by
      have h1 : dist (ray c e b) y < r := hb1
      rw [uIcc_of_ge (h1.le.trans (hrε.le.trans ha1))]
      exact ⟨h1.le, hrε.le.trans ha1⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc hcont hmem
    exact ⟨t, hx (hsub ht), ht'⟩
  obtain ⟨y', hy'S, hy'⟩ := (isCompact_sphere y r).exists_mapClusterPt_of_frequently hcross
  have h1 : y' ≠ y := Metric.ne_of_mem_sphere hy'S hr0.ne'
  refine hρ ⟨?_, h1⟩ (cluster_fixed hc he hper hy')
  rw [Metric.mem_ball, Metric.mem_sphere.1 hy'S]; exact hrρ

end

end

section

section

variable {c e : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n) (hper : e ^ 2 ^ n = e)
  {y : ℂ} (hfix : orbit c n y = y) (hy0 : escape c y = 0)
  (hy : Tendsto (fun s : ℝ => ray c e s) (𝓝[>] 0) (𝓝 y))
include hc he hper hfix hy0 hy

/-- The landing point is not attracting. -/
theorem one_le_multiplier : 1 ≤ ‖deriv (orbit c n) y‖ := by
  by_contra hlt
  obtain ⟨q, hq1, hq2⟩ := exists_between (not_le.1 hlt)
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq1.le
  have hd := (differentiable_orbit c n y).hasDerivAt
  have h1 : ∀ᶠ z in 𝓝 y, ‖orbit c n z - y‖ ≤ q * ‖z - y‖ := by
    have h := (hasDerivAt_iff_isLittleO.1 hd).def (sub_pos.2 hq1)
    filter_upwards [h] with z hz
    rw [hfix] at hz
    have e1 : orbit c n z - y = (orbit c n z - y - (z - y) • deriv (orbit c n) y) +
        (z - y) • deriv (orbit c n) y := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    nlinarith
  obtain ⟨x, hx0, hx⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hy.eventually h1)
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hx0' : (0 : ℝ) < x := hx0
  have hstep : ∀ s : ℝ, 0 < s → s < x →
      ‖ray c e s - y‖ ≤ q * ‖ray c e ((s / 2 ^ n : ℝ) : ℂ) - y‖ := by
    intro s hs hsx
    have h3 := hx (show s / 2 ^ n ∈ Ioo 0 x from
      ⟨div_pos hs (by positivity), (div_le_self hs.le h2).trans_lt hsx⟩)
    have h4 : ‖orbit c n (ray c e ((s / 2 ^ n : ℝ) : ℂ)) - y‖ ≤ _ := h3
    rwa [ray_periodic_div hc he hper hs] at h4
  set s := x / 2 with hs
  have hs0 : 0 < s := by positivity
  have hiter : ∀ k : ℕ, ‖ray c e s - y‖ ≤ q ^ k * ‖ray c e ((s / (2 ^ n) ^ k : ℝ) : ℂ) - y‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) < (2 ^ n) ^ k := by positivity
      have h3 := hstep (s / (2 ^ n) ^ k) (div_pos hs0 hk)
        ((div_le_self hs0.le (one_le_pow₀ h2)).trans_lt (by rw [hs]; linarith))
      have e1 : s / (2 ^ n) ^ k / 2 ^ n = s / (2 ^ n) ^ (k + 1) := by
        rw [div_div, ← pow_succ]
      rw [e1] at h3
      calc _ ≤ _ := ih
        _ ≤ q ^ k * (q * _) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, escape c z ≤ s → ‖z - y‖ ≤ B := by
    have hbd : Bornology.IsBounded {z | escape c z ≤ s} := by
      rw [Bornology.isBounded_def]
      filter_upwards [eventually_level (bounded_norm hc) s] with z hz h
      exact absurd hz (not_lt.2 h)
    obtain ⟨B, hB⟩ := hbd.exists_norm_le
    exact ⟨B + ‖y‖, fun z hz => (norm_sub_le _ _).trans (by linarith [hB z hz])⟩
  have hle : ∀ k : ℕ, ‖ray c e s - y‖ ≤ q ^ k * B := by
    intro k
    refine (hiter k).trans ?_
    have hk : (0 : ℝ) < s / (2 ^ n) ^ k := by positivity
    gcongr
    refine hB _ ?_
    rw [escape_ray hc he (by rw [Complex.ofReal_re]; exact hk), Complex.ofReal_re]
    exact div_le_self hs0.le (one_le_pow₀ h2)
  have hlim : Tendsto (fun k : ℕ => q ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq2).mul_const B
  have h3 := ge_of_tendsto' hlim hle
  have h4 : ray c e s = y := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _)))
  exact psi_not_mem hc (one_lt_exp_mul he (by rw [Complex.ofReal_re]; exact hs0)) hy0 h4

omit hper hfix hy0 in
/-- The ray approaches its landing point uniformly in the sector `0 ≤ arg ζ ≤ 1`. -/
theorem ray_sector_tendsto {ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a →
    u.im ∈ Icc (0 : ℝ) 1 → ‖ray c e (Complex.exp u) - y‖ < ε := by
  obtain ⟨x, hx0, hx⟩ := ray_osc_chain hc he 40 (by norm_num) (half_pos hε)
  obtain ⟨x', hx'0, hx'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hy.eventually (Metric.ball_mem_nhds y (half_pos hε)))
  have hx'0' : (0 : ℝ) < x' := hx'0
  set X := min x x' / 2 with hX
  have hX0 : 0 < X := by positivity
  have hXx : X < x := by have := min_le_left x x'; linarith
  have hXx' : X < x' := by have := min_le_right x x'; linarith
  refine ⟨Real.log X, fun u hu hv => ?_⟩
  set r := Real.exp u.re with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hrX : r ≤ X := by
    rw [hr, ← Real.exp_log hX0]; exact Real.exp_le_exp.2 hu
  have hcos : 1 / 2 ≤ Real.cos u.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u.im)
    nlinarith [hv.1, hv.2]
  have hre : (Complex.exp u).re = r * Real.cos u.im := Complex.exp_re u
  have h1 := hx (r / 2) r (Complex.exp u) (by positivity) (by rw [Complex.ofReal_re]; linarith)
    (by rw [hre]; nlinarith) (by rw [Complex.ofReal_re]; linarith)
    (by rw [hre]; nlinarith [Real.cos_le_one u.im]) ?_
  · have h2 : ray c e r ∈ Metric.ball y (ε / 2) := hx' ⟨hr0, hrX.trans_lt hXx'⟩
    rw [Metric.mem_ball, dist_eq_norm] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (ray c e (Complex.exp u)) (ray c e r) y
    linarith
  · have h2 := norm_sub_le (Complex.exp u) (r : ℂ)
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h2
    push_cast
    linarith

/-- **An indifferent landing point has multiplier one.** -/
theorem multiplier_eq_one (hn : 0 < n) (hl : ‖deriv (orbit c n) y‖ = 1) :
    deriv (orbit c n) y = 1 := by
  by_contra hne1
  set g := orbit c n with hg
  set lam := deriv g y with hlam
  have hlam0 : lam ≠ 0 := norm_pos_iff.1 (by rw [hl]; exact one_pos)
  set ell : ℝ := n * Real.log 2 with hell
  have hell0 : 0 < ell := mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
  have hexpell : Complex.exp (ell : ℂ) = 2 ^ n := by
    rw [← Complex.ofReal_exp, hell, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    push_cast; rfl
  -- a logarithm of `ray - y` on a strip
  set U : Set ℂ := {u | -(1 / 4) < u.im ∧ u.im < 5 / 4} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hUc : Convex ℝ U := by
    have h1 := (convex_Ioo (-(1 / 4) : ℝ) (5 / 4)).linear_preimage Complex.imLm
    exact h1
  have hcos : ∀ u ∈ U, 0 < (Complex.exp u).re := by
    intro u hu
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u.im)
    nlinarith [hu.1, hu.2]
  set P : ℂ → ℂ := fun u => ray c e (Complex.exp u) - y with hP
  have hP0 : ∀ u ∈ U, P u ≠ 0 := fun u hu =>
    sub_ne_zero.2 (psi_not_mem hc (one_lt_exp_mul he (hcos u hu)) hy0)
  have hPd : DifferentiableOn ℂ P U :=
    ((ray_differentiableOn hc he).comp Complex.differentiable_exp.differentiableOn hcos).sub_const _
  obtain ⟨H, hH1, hH2⟩ := exists_log_of_convex hUc hUo ⟨0, by simp [hU]⟩ hPd hP0
  have hshift : ∀ u ∈ U, ∀ t : ℝ, u + t ∈ U := by
    intro u hu t
    simpa [hU] using hu
  have hfun : ∀ u ∈ U, P (u + ell) = g (ray c e (Complex.exp u)) - y := by
    intro u hu
    simp only [hP]
    rw [Complex.exp_add, hexpell, mul_comm, ← ray_periodic hc he hper (hcos u hu)]
  -- the quotient of consecutive values
  set Q : ℂ → ℂ := fun u => P (u + ell) / P u / lam with hQ
  have hstrip : ∀ u : ℂ, u.im ∈ Icc (0 : ℝ) 1 → u ∈ U := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hQnear : ∀ η : ℝ, 0 < η → ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 →
      ‖Q u - 1‖ ≤ η := by
    intro η hη
    have hd := (differentiable_orbit c n y).hasDerivAt
    have h1 := (hasDerivAt_iff_isLittleO.1 hd).def hη
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨a, ha⟩ := ray_sector_tendsto hc he hy hε
    refine ⟨a, fun u hu hv => ?_⟩
    have h3 : ‖g (ray c e (Complex.exp u)) - g y - (ray c e (Complex.exp u) - y) • lam‖ ≤
        η * ‖ray c e (Complex.exp u) - y‖ := h2 (by rw [dist_eq_norm]; exact ha u hu hv)
    have hu' := hstrip u hv
    have h4 := hP0 u hu'
    have h5 : 0 < ‖P u‖ := norm_pos_iff.2 h4
    rw [hfix] at h3
    have e1 : Q u - 1 = (g (ray c e (Complex.exp u)) - y - P u * lam) / (P u * lam) := by
      simp only [hQ]
      rw [hfun u hu']
      field_simp
    rw [e1, norm_div, norm_mul, hl, mul_one, div_le_iff₀ h5]
    simpa [hP, smul_eq_mul] using h3
  -- the drift of the logarithm
  obtain ⟨a₁, ha₁⟩ := hQnear (1 / 4) (by norm_num)
  set Δ : ℂ → ℂ := fun u => H (u + ell) - H u with hΔ
  have hΔexp : ∀ u ∈ U, Complex.exp (Δ u) = Q u * lam := by
    intro u hu
    simp only [hΔ, hQ]
    rw [Complex.exp_sub, hH2 _ (hshift u hu ell), hH2 u hu, div_mul_cancel₀ _ hlam0]
  set Str : Set ℂ := Iic a₁ ×ℂ Icc (0 : ℝ) 1 with hSt
  have hStU : Str ⊆ U := fun u hu => hstrip u hu.2
  have hStp : IsPreconnected Str := by
    have h1 : Convex ℝ Str := ((convex_Iic a₁).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
    exact h1.isPreconnected
  have hHc := hH1.continuousOn
  have hΔc : ContinuousOn Δ Str :=
    (hHc.comp (by fun_prop) fun u hu => hshift u (hStU hu) ell).sub (hHc.mono hStU)
  have hQc : ContinuousOn Q Str :=
    (((hPd.continuousOn.comp (by fun_prop) fun u hu => hshift u (hStU hu) ell)).div
      (hPd.continuousOn.mono hStU) fun u hu => hP0 u (hStU hu)).div_const _
  have hu₀ : (a₁ : ℂ) ∈ Str := by
    rw [hSt, Complex.mem_reProdIm]; simp
  set β := Δ a₁ - Complex.log (Q a₁) with hβ
  have hβexp : Complex.exp β = lam := by
    have h1 := Complex.slitPlane_ne_zero
      (MandelbrotRays.mem_slitPlane_near (ha₁ _ hu₀.1 hu₀.2))
    rw [hβ, Complex.exp_sub, hΔexp _ (hStU hu₀), Complex.exp_log h1, mul_div_cancel_left₀ _ h1]
  have hΔeq : ∀ u ∈ Str, Δ u = β + Complex.log (Q u) := by
    intro u hu
    have h1 : ContinuousOn (fun u => Δ u - Complex.log (Q u) - β) Str :=
      (hΔc.sub (hQc.clog fun u hu => MandelbrotRays.mem_slitPlane_near (ha₁ u hu.1 hu.2))).sub
        continuousOn_const
    have h2 : ∀ u ∈ Str, Complex.exp (Δ u - Complex.log (Q u) - β) = 1 := by
      intro u hu
      have h3 := Complex.slitPlane_ne_zero
        (MandelbrotRays.mem_slitPlane_near (ha₁ u hu.1 hu.2))
      rw [Complex.exp_sub, Complex.exp_sub, hΔexp u (hStU hu), Complex.exp_log h3, hβexp,
        mul_div_cancel_left₀ _ h3, div_self hlam0]
    have h3 := eq_of_exp_eq_one hStp h1 h2 hu hu₀
    simp only [hβ] at h3 ⊢
    linear_combination h3
  have hβre : β.re = 0 := by
    have h1 := congrArg norm hβexp
    rw [Complex.norm_exp, hl] at h1
    exact Real.exp_eq_one_iff _ |>.1 h1
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, Complex.exp_zero] at hβexp
    exact hne1 hβexp.symm
  set b := ‖β‖ with hb
  have hb0 : 0 < b := norm_pos_iff.2 hβ0
  -- choose the accuracy
  have hpi := Real.pi_pos
  set ε := min (b / 2) (b ^ 2 / (32 * Real.pi * ell)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨a₂, ha₂⟩ := hQnear (min (1 / 4) (2 / 3 * ε)) (by positivity)
  set a₀ := min (min a₁ a₂) 0 with ha₀
  have hΔnear : ∀ u : ℂ, u.re ≤ a₀ → u.im ∈ Icc (0 : ℝ) 1 → ‖Δ u - β‖ ≤ ε := by
    intro u hu hv
    have h1 := ha₂ u (hu.trans ((min_le_left _ _).trans (min_le_right _ _))) hv
    rw [hΔeq u ⟨hu.trans ((min_le_left _ _).trans (min_le_left _ _)), hv⟩, add_sub_cancel_left]
    have h2 := Complex.norm_log_one_add_half_le_self (z := Q u - 1)
      (h1.trans ((min_le_left _ _).trans (by norm_num)))
    rw [add_sub_cancel] at h2
    have h3 := h1.trans (min_le_right _ _)
    linarith
  -- telescoping
  have htel : ∀ (j : ℕ) (u : ℂ), u.re ≤ a₀ → u.im ∈ Icc (0 : ℝ) 1 →
      ‖H u - H (u - j * ell) - j * β‖ ≤ j * ε := by
    intro j
    induction j with
    | zero => intro u _ _; simp
    | succ j ih =>
      intro u hu hv
      have h1 := ih u hu hv
      have hre : (u - ((j + 1 : ℕ) : ℂ) * ell).re = u.re - (j + 1) * ell := by simp
      have him : (u - ((j + 1 : ℕ) : ℂ) * ell).im = u.im := by simp
      have h2 := hΔnear (u - ((j + 1 : ℕ) : ℂ) * ell)
        (by rw [hre]; have : 0 ≤ (j + 1) * ell := by positivity
            linarith) (by rw [him]; exact hv)
      have e1 : u - ((j + 1 : ℕ) : ℂ) * ell + ell = u - j * ell := by push_cast; ring
      simp only [hΔ] at h2
      rw [e1] at h2
      have e2 : H u - H (u - ((j + 1 : ℕ) : ℂ) * ell) - ((j + 1 : ℕ) : ℂ) * β =
          (H u - H (u - j * ell) - j * β) +
            (H (u - j * ell) - H (u - ((j + 1 : ℕ) : ℂ) * ell) - β) := by push_cast; ring
      rw [e2]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      push_cast
      ring
  -- a bound at the top scale
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u ∈ Icc (a₀ - ell) a₀ ×ℂ Icc (0 : ℝ) 1, |(H u).re| ≤ C := by
    have hcomp : IsCompact (Icc (a₀ - ell) a₀ ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hHc.mono fun u hu => hstrip u hu.2)
    exact ⟨C, fun u hu => (Complex.abs_re_le_norm _).trans (hC u hu)⟩
  -- the inequality for `N` steps
  have hmain : ∀ N : ℕ, 0 < N → N * (b ^ 2 / (8 * ell)) ≤ 4 * Real.pi * C := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set S := Icc (a₀ - N * ell) a₀ ×ℂ Icc (0 : ℝ) 1 with hS
    have hSU : S ⊆ U := fun u hu => hstrip u hu.2
    have hbdS : ∀ u ∈ S, |(H u).re| ≤ C + N * ε := by
      intro u hu
      set j := ⌊(a₀ - u.re) / ell⌋₊ with hj
      have h0 : 0 ≤ (a₀ - u.re) / ell := div_nonneg (by linarith [hu.1.2]) hell0.le
      have h1 : (j : ℝ) * ell ≤ a₀ - u.re := by
        rw [← le_div_iff₀ hell0]; exact Nat.floor_le h0
      have h2 : a₀ - u.re < (j + 1) * ell := by
        rw [← div_lt_iff₀ hell0]; exact Nat.lt_floor_add_one _
      have h3 : (j : ℝ) ≤ N := by
        have : (j : ℝ) * ell ≤ N * ell := h1.trans (by linarith [hu.1.1])
        exact le_of_mul_le_mul_right this hell0
      have hre : (u + (j : ℂ) * ell).re = u.re + j * ell := by simp
      have him : (u + (j : ℂ) * ell).im = u.im := by simp
      have h4 := htel j (u + j * ell) (by rw [hre]; linarith) (by rw [him]; exact hu.2)
      rw [add_sub_cancel_right] at h4
      have h5 := (Complex.abs_re_le_norm _).trans h4
      have h6 := hC (u + j * ell) (by
        rw [Complex.mem_reProdIm, hre, him]
        exact ⟨⟨by linarith, by linarith⟩, hu.2⟩)
      have h7 : ((j : ℂ) * β).re = 0 := by simp [hβre]
      rw [Complex.sub_re, Complex.sub_re, h7, sub_zero] at h5
      rw [abs_le] at h5 h6 ⊢
      have h8 : j * ε ≤ N * ε := by gcongr
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    have hla := length_area (H := H) (H' := deriv H) (a := a₀ - N * ell) (b := a₀)
      (D := N * (b / 2)) (m := Real.exp (-(C + N * ε))) (M := Real.exp (C + N * ε))
      (by nlinarith) (by positivity) (Real.exp_pos _)
      (fun u hu => (hH1.differentiableAt (hUo.mem_nhds (hSU hu))).hasDerivAt)
      ((hH1.deriv hUo).continuousOn.mono hSU) ?_ ?_ ?_
    · rw [Real.log_exp, Real.log_exp] at hla
      have e1 : (N * (b / 2)) ^ 2 / (a₀ - (a₀ - N * ell)) = 2 * (N * (b ^ 2 / (8 * ell))) := by
        field_simp; ring
      rw [e1] at hla
      have h1 : ε ≤ b ^ 2 / (32 * Real.pi * ell) := min_le_right _ _
      have h2 : 4 * Real.pi * ε ≤ b ^ 2 / (8 * ell) := by
        calc 4 * Real.pi * ε ≤ 4 * Real.pi * (b ^ 2 / (32 * Real.pi * ell)) := by gcongr
          _ = _ := by field_simp; norm_num
      have h3 : N * (4 * Real.pi * ε) ≤ N * (b ^ 2 / (8 * ell)) := by gcongr
      nlinarith
    · intro u hu v hv huv
      have hsm : ∀ u ∈ S, 0 < (Complex.exp u).re ∧
          -Real.pi < (Complex.exp u).im ∧ (Complex.exp u).im ≤ Real.pi := by
        intro u hu
        have h1 : ‖Complex.exp u‖ ≤ 1 := by
          rw [Complex.norm_exp]
          exact Real.exp_le_one_iff.2 (hu.1.2.trans (min_le_right _ _))
        have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
        have h3 := Real.two_le_pi
        exact ⟨hcos u (hSU hu), by linarith [h2.1], by linarith [h2.2]⟩
      have h1 : P u = P v := by
        rw [← hH2 u (hSU hu), ← hH2 v (hSU hv)]; exact huv
      have h2 := ray_injOn hc he (hsm u hu) (hsm v hv) (sub_left_inj.1 h1)
      have h3 := Real.two_le_pi
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hu.2.1]) (by linarith [hu.2.2])
        (by linarith [hv.2.1]) (by linarith [hv.2.2]) h2
    · intro u hu
      have h1 := abs_le.1 (hbdS u hu)
      rw [Complex.norm_exp]
      exact ⟨Real.exp_le_exp.2 h1.1, Real.exp_le_exp.2 h1.2⟩
    · intro v hv
      have hre : ((a₀ : ℂ) + v * Complex.I).re = a₀ := by simp
      have him : ((a₀ : ℂ) + v * Complex.I).im = v := by simp
      have h1 := htel N (a₀ + v * Complex.I) hre.le (by rw [him]; exact hv)
      have e1 : (a₀ : ℂ) + v * Complex.I - N * ell = ((a₀ - N * ell : ℝ) : ℂ) + v * Complex.I := by
        push_cast; ring
      rw [e1] at h1
      have h2 : ‖(N : ℂ) * β‖ = N * b := by rw [norm_mul, Complex.norm_natCast]
      have h3 := norm_sub_norm_le ((N : ℂ) * β) (H (a₀ + v * Complex.I) -
        H (((a₀ - N * ell : ℝ) : ℂ) + v * Complex.I))
      rw [norm_sub_rev ((N : ℂ) * β), h2] at h3
      have h4 : N * ε ≤ N * (b / 2) := by gcongr; exact min_le_left _ _
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.pi * C / (b ^ 2 / (8 * ell)))
  have h1 := hmain (N + 1) (by omega)
  rw [div_lt_iff₀ (by positivity)] at hN
  push_cast at h1
  have : 0 < b ^ 2 / (8 * ell) := by positivity
  linarith

end

end

end RayLanding
