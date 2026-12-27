import FirstMandelbrotCut

/-!
# The limbs of the Mandelbrot set shrink

1. `ray_log`: the logarithm of a periodic ray, seen from its landing point, moves by almost the
   same amount over each period.  This amount is the drift `β` (`HasDrift`), and `exp β` is the
   multiplier.
2. `length_area_sum`: the length-area estimate for several rays at once.  Rays with different
   directions are disjoint, so their areas add up.
3. `multiplier_inequality`: if `q` different rays of period `n` land at one point, then the drift
   `β` of one of them satisfies `q ‖β‖² ≤ 2π n log 2 · Re β`.
4. `HasDrift.iterate`: at a fixed point all rays of a cycle have the same drift.  So if a ray of
   exact period `q` lands at a fixed point, the multiplier of that point is within `25 / q` of the
   root of unity `2 y / exp (β / q)` (`multiplier_near_root`), and the parameter is within `44 / q`
   of the main cardioid (`limb_near_cardioid`).
5. `drift_continuous`: the drift is continuous in the parameter.  So the root of unity is the same
   on a connected set of such parameters, and that set has diameter at most `88 / q`
   (`limb_diameter`).
-/

open Set Filter Topology MeasureTheory QuadraticEscape
open scoped ENNReal

namespace RayLanding

open MandelbrotConnected MandelbrotExterior JuliaExterior

section

/-- **Length-area inequality, lower half.**  Let `H` be holomorphic near the rectangle
`[a, b] × [0, 1]`, with `exp ∘ H` injective on it.  If `H` moves by at least `D` along every
horizontal side-to-side segment, then the image of `exp ∘ H` has area at least `D² / (b - a)` in
the metric `|dw| / |w|`. -/
theorem le_area_image {H H' : ℂ → ℂ} {a b D : ℝ} (hab : a < b) (hD : 0 ≤ D)
    (hH : ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, HasDerivAt H (H' z) z)
    (hH' : ContinuousOn H' (Icc a b ×ℂ Icc (0 : ℝ) 1))
    (hinj : InjOn (fun z => Complex.exp (H z)) (Icc a b ×ℂ Icc (0 : ℝ) 1))
    (hmove : ∀ v ∈ Icc (0 : ℝ) 1, D ≤ ‖H (b + v * Complex.I) - H (a + v * Complex.I)‖) :
    ENNReal.ofReal (D ^ 2 / (b - a)) ≤
      ∫⁻ w in (fun z => Complex.exp (H z)) '' (Icc a b ×ℂ Icc (0 : ℝ) 1),
        ENNReal.ofReal (1 / ‖w‖ ^ 2) := by
  set S := Icc a b ×ℂ Icc (0 : ℝ) 1 with hS
  have hSm : MeasurableSet S :=
    (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Icc)
  have hL : 0 < b - a := sub_pos.2 hab
  have hmem : ∀ x ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1, (x : ℂ) + v * Complex.I ∈ S := by
    intro x hx v hv
    rw [hS, Complex.mem_reProdIm]
    simpa using ⟨hx, hv⟩
  have hup : ∫⁻ w in (fun z => Complex.exp (H z)) '' S, ENNReal.ofReal (1 / ‖w‖ ^ 2) =
      ∫⁻ z in S, ENNReal.ofReal (‖H' z‖ ^ 2) := by
    rw [lintegral_image_inv_sq (f := fun z => Complex.exp (H z))
      (f' := fun z => Complex.exp (H z) * H' z) hSm (fun z hz => (hH z hz).cexp) hinj]
    refine setLIntegral_congr_fun hSm fun z _ => ?_
    simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [hup]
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
  rw [hfub]
  calc ENNReal.ofReal (D ^ 2 / (b - a))
      = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (D ^ 2 / (b - a)) := by simp
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc hseg

/-- **Length-area inequality for several strips.**  If finitely many such images are pairwise
disjoint and lie in one annulus, their bounds add up. -/
theorem length_area_sum {ι : Type*} [Fintype ι] {H H' : ι → ℂ → ℂ} {a b m M : ℝ} {D : ι → ℝ}
    (hab : a < b) (hD : ∀ i, 0 ≤ D i) (hm : 0 < m) (hmM : m ≤ M)
    (hH : ∀ i, ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, HasDerivAt (H i) (H' i z) z)
    (hH' : ∀ i, ContinuousOn (H' i) (Icc a b ×ℂ Icc (0 : ℝ) 1))
    (hinj : ∀ i, InjOn (fun z => Complex.exp (H i z)) (Icc a b ×ℂ Icc (0 : ℝ) 1))
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, ∀ w ∈ Icc a b ×ℂ Icc (0 : ℝ) 1,
      Complex.exp (H i z) ≠ Complex.exp (H j w))
    (hbd : ∀ i, ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1,
      m ≤ ‖Complex.exp (H i z)‖ ∧ ‖Complex.exp (H i z)‖ ≤ M)
    (hmove : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1,
      D i ≤ ‖H i (b + v * Complex.I) - H i (a + v * Complex.I)‖) :
    ∑ i, D i ^ 2 / (b - a) ≤ 2 * Real.pi * (Real.log M - Real.log m) := by
  set S := Icc a b ×ℂ Icc (0 : ℝ) 1 with hS
  set E : ι → Set ℂ := fun i => (fun z => Complex.exp (H i z)) '' S with hE
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hEm : ∀ i, MeasurableSet (E i) := fun i => by
    refine (hSc.image_of_continuousOn ?_).measurableSet
    exact Complex.continuous_exp.comp_continuousOn
      fun z hz => (hH i z hz).continuousAt.continuousWithinAt
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact hdisj i j hij z hz w hw h.symm
  have h1 := lintegral_annulus_le (T := ⋃ i, E i) hm (M := M) (by
    rintro _ ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩; exact hbd i z hz)
  rw [lintegral_iUnion hEm hEd, tsum_fintype] at h1
  have h2 : ∑ i, ENNReal.ofReal (D i ^ 2 / (b - a)) ≤
      ENNReal.ofReal (2 * Real.pi * (Real.log M - Real.log m)) :=
    (Finset.sum_le_sum fun i _ => le_area_image hab (hD i) (hH i) (hH' i) (hinj i) (hmove i)).trans h1
  have hL : 0 < b - a := sub_pos.2 hab
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity] at h2
  have hpos : 0 ≤ 2 * Real.pi * (Real.log M - Real.log m) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.log_le_log hm hmM))
  exact (ENNReal.ofReal_le_ofReal_iff hpos).1 h2

/-- The strip on which the logarithms of rays are taken. -/
def strip : Set ℂ := {u | -(1 / 4) < u.im ∧ u.im < 5 / 4}

/-- **The logarithm of a ray at its landing point** moves by almost the same amount `β` over each
period, and `exp β` is the multiplier. -/
theorem ray_log {c e : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hper : e ^ 2 ^ n = e)
    {y : ℂ} (hfix : orbit c n y = y) (hy0 : escape c y = 0)
    (hy : Tendsto (fun s : ℝ => ray c e s) (𝓝[>] 0) (𝓝 y)) (hlam0 : deriv (orbit c n) y ≠ 0) :
    ∃ (H : ℂ → ℂ) (β : ℂ), DifferentiableOn ℂ H strip ∧
      (∀ u ∈ strip, Complex.exp (H u) = ray c e (Complex.exp u) - y) ∧
      Complex.exp β = deriv (orbit c n) y ∧
      ∀ ε > 0, ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 →
        ‖H (u + (n * Real.log 2 : ℝ)) - H u - β‖ ≤ ε := by
  set g := orbit c n with hg
  set lam := deriv g y with hlam
  set ell : ℝ := n * Real.log 2 with hell
  have hexpell : Complex.exp (ell : ℂ) = 2 ^ n := by
    rw [← Complex.ofReal_exp, hell, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    push_cast; rfl
  -- a logarithm of `ray - y` on a strip
  set U : Set ℂ := strip with hU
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
  obtain ⟨H, hH1, hH2⟩ := exists_log_of_convex hUc hUo ⟨0, by simp [hU, strip]⟩ hPd hP0
  have hshift : ∀ u ∈ U, ∀ t : ℝ, u + t ∈ U := by
    intro u hu t
    simpa [hU, strip] using hu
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
    have hl0 : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
    have h1 := (hasDerivAt_iff_isLittleO.1 hd).def (mul_pos hη hl0)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨a, ha⟩ := ray_sector_tendsto hc he hy hε
    refine ⟨a, fun u hu hv => ?_⟩
    have h3 : ‖g (ray c e (Complex.exp u)) - g y - (ray c e (Complex.exp u) - y) • lam‖ ≤
        η * ‖lam‖ * ‖ray c e (Complex.exp u) - y‖ := h2 (by rw [dist_eq_norm]; exact ha u hu hv)
    have hu' := hstrip u hv
    have h4 := hP0 u hu'
    have h5 : 0 < ‖P u‖ := norm_pos_iff.2 h4
    rw [hfix] at h3
    have e1 : Q u - 1 = (g (ray c e (Complex.exp u)) - y - P u * lam) / (P u * lam) := by
      simp only [hQ]
      rw [hfun u hu']
      field_simp
    rw [e1, norm_div, norm_mul, div_le_iff₀ (mul_pos h5 hl0)]
    refine le_trans ?_ (h3.trans (le_of_eq (by simp only [hP]; ring)))
    simp [hP, smul_eq_mul]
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
  refine ⟨H, β, hH1, hH2, hβexp, fun ε hε => ?_⟩
  obtain ⟨a₂, ha₂⟩ := hQnear (min (1 / 4) (2 / 3 * ε)) (by positivity)
  refine ⟨min a₁ a₂, fun u hu hv => ?_⟩
  have h1 := ha₂ u (hu.trans (min_le_right _ _)) hv
  change ‖Δ u - β‖ ≤ ε
  rw [hΔeq u ⟨hu.trans (min_le_left _ _), hv⟩, add_sub_cancel_left]
  have h2 := Complex.norm_log_one_add_half_le_self (z := Q u - 1)
    (h1.trans ((min_le_left _ _).trans (by norm_num)))
  rw [add_sub_cancel] at h2
  have h3 := h1.trans (min_le_right _ _)
  linarith

end

section

/-- The logarithm of the ray in the direction `e`, seen from `y`, moves by `β` over a period of
length `ell`, asymptotically. -/
def HasDrift (c e : ℂ) (ell : ℝ) (y β : ℂ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H strip ∧
    (∀ u ∈ strip, Complex.exp (H u) = ray c e (Complex.exp u) - y) ∧
    ∀ ε > 0, ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 → ‖H (u + ell) - H u - β‖ ≤ ε

/-- Bounds for the logarithm of a ray over `N` periods, below a height where the drift over one
period is known up to `ε`. -/
theorem drift {H : ℂ → ℂ} {β : ℂ} {ell ε a : ℝ} (hell : 0 < ell) (hε : 0 < ε)
    (hH : DifferentiableOn ℂ H strip)
    (hdr : ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 → ‖H (u + ell) - H u - β‖ ≤ ε)
    (hβ : 0 ≤ β.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∀ u ∈ Icc (a - N * ell) a ×ℂ Icc (0 : ℝ) 1,
        -(C + N * β.re + N * ε) ≤ (H u).re ∧ (H u).re ≤ C + N * ε) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, N * (‖β‖ - ε) ≤
        ‖H (a + v * Complex.I) - H (((a - N * ell : ℝ) : ℂ) + v * Complex.I)‖ := by
  have hstrip : ∀ u : ℂ, u.im ∈ Icc (0 : ℝ) 1 → u ∈ strip := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htel : ∀ (j : ℕ) (u : ℂ), u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 →
      ‖H u - H (u - j * ell) - j * β‖ ≤ j * ε := by
    intro j
    induction j with
    | zero => intro u _ _; simp
    | succ j ih =>
      intro u hu hv
      have h1 := ih u hu hv
      have hre : (u - ((j + 1 : ℕ) : ℂ) * ell).re = u.re - (j + 1) * ell := by simp
      have him : (u - ((j + 1 : ℕ) : ℂ) * ell).im = u.im := by simp
      have h2 := hdr (u - ((j + 1 : ℕ) : ℂ) * ell)
        (by rw [hre]; have : 0 ≤ (j + 1) * ell := by positivity
            linarith) (by rw [him]; exact hv)
      have e1 : u - ((j + 1 : ℕ) : ℂ) * ell + ell = u - j * ell := by push_cast; ring
      rw [e1] at h2
      have e2 : H u - H (u - ((j + 1 : ℕ) : ℂ) * ell) - ((j + 1 : ℕ) : ℂ) * β =
          (H u - H (u - j * ell) - j * β) +
            (H (u - j * ell) - H (u - ((j + 1 : ℕ) : ℂ) * ell) - β) := by push_cast; ring
      rw [e2]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      push_cast
      ring
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u ∈ Icc (a - ell) a ×ℂ Icc (0 : ℝ) 1, |(H u).re| ≤ C := by
    have hcomp : IsCompact (Icc (a - ell) a ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hH.continuousOn.mono fun u hu => hstrip u hu.2)
    exact ⟨C, fun u hu => (Complex.abs_re_le_norm _).trans (hC u hu)⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a (by
    rw [Complex.mem_reProdIm]; simp [hell.le]))
  refine ⟨C, hC0, fun N => ⟨fun u hu => ?_, fun v hv => ?_⟩⟩
  · set j := ⌊(a - u.re) / ell⌋₊ with hj
    have h0 : 0 ≤ (a - u.re) / ell := div_nonneg (by linarith [hu.1.2]) hell.le
    have h1 : (j : ℝ) * ell ≤ a - u.re := by
      rw [← le_div_iff₀ hell]; exact Nat.floor_le h0
    have h2 : a - u.re < (j + 1) * ell := by
      rw [← div_lt_iff₀ hell]; exact Nat.lt_floor_add_one _
    have h3 : (j : ℝ) ≤ N := by
      have : (j : ℝ) * ell ≤ N * ell := h1.trans (by linarith [hu.1.1])
      exact le_of_mul_le_mul_right this hell
    have hre : (u + (j : ℂ) * ell).re = u.re + j * ell := by simp
    have him : (u + (j : ℂ) * ell).im = u.im := by simp
    have h4 := htel j (u + j * ell) (by rw [hre]; linarith) (by rw [him]; exact hu.2)
    rw [add_sub_cancel_right] at h4
    have h5 := (Complex.abs_re_le_norm _).trans h4
    have h6 := hC (u + j * ell) (by
      rw [Complex.mem_reProdIm, hre, him]
      exact ⟨⟨by linarith, by linarith⟩, hu.2⟩)
    have h7 : ((j : ℂ) * β).re = j * β.re := by simp
    rw [Complex.sub_re, Complex.sub_re, h7] at h5
    rw [abs_le] at h5 h6
    have h8 : j * ε ≤ N * ε := by gcongr
    have h9 : j * β.re ≤ N * β.re := by gcongr
    have h10 : 0 ≤ j * β.re := by positivity
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  · have hre : ((a : ℂ) + v * Complex.I).re = a := by simp
    have him : ((a : ℂ) + v * Complex.I).im = v := by simp
    have h1 := htel N (a + v * Complex.I) hre.le (by rw [him]; exact hv)
    have e1 : (a : ℂ) + v * Complex.I - N * ell = ((a - N * ell : ℝ) : ℂ) + v * Complex.I := by
      push_cast; ring
    rw [e1] at h1
    have h2 : ‖(N : ℂ) * β‖ = N * ‖β‖ := by rw [norm_mul, Complex.norm_natCast]
    have h3 := norm_sub_norm_le ((N : ℂ) * β) (H (a + v * Complex.I) -
      H (((a - N * ell : ℝ) : ℂ) + v * Complex.I))
    rw [norm_sub_rev ((N : ℂ) * β), h2] at h3
    linarith

/-- The arithmetic of the length-area estimate over `N` periods. -/
theorem drift_arith {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {N ell ε b C : ℝ}
    (hN : 0 < N) (hell : 0 < ell) (hε : 0 < ε)
    (h : ∑ i, max (N * (x i - ε)) 0 ^ 2 / (N * ell) ≤
      2 * Real.pi * (C + N * ε - -(C + N * b + N * ε))) :
    N * (∑ i, x i ^ 2 - 2 * Real.pi * ell * b) - N * (ε * (2 * ∑ i, x i + 4 * Real.pi * ell)) ≤
      4 * Real.pi * ell * C := by
  have h2 : ∑ i, N / ell * (x i ^ 2 - 2 * ε * x i) ≤
      ∑ i, max (N * (x i - ε)) 0 ^ 2 / (N * ell) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [le_div_iff₀ (by positivity)]
    have e1 : N / ell * (x i ^ 2 - 2 * ε * x i) * (N * ell) =
        N ^ 2 * (x i ^ 2 - 2 * ε * x i) := by field_simp
    rw [e1]
    rcases le_total 0 (x i - ε) with h | h
    · rw [max_eq_left (mul_nonneg hN.le h)]
      nlinarith [sq_nonneg (N * ε)]
    · have : x i ^ 2 - 2 * ε * x i ≤ 0 := by nlinarith [hx i]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by positivity)
  have h3 := h2.trans h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_eq_mul_div,
    div_le_iff₀ hell] at h3
  linarith

/-- Two rays with different directions do not meet, and one ray does not meet itself, near their
landing point. -/
theorem ray_separated {c d d' : ℂ} (hc : c ∈ bounded) (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1) {z w : ℂ}
    (hz : 0 < z.re) (hw : 0 < w.re) (hz1 : ‖z‖ ≤ 1) (hw1 : ‖w‖ ≤ 1)
    (h : ray c d z = ray c d' w) :
    ‖d - d'‖ ≤ 2 * (‖z‖ + ‖w‖) ∧ (d = d' → z = w) := by
  have h2 := psi_injOn hc (one_lt_exp_mul hd hz) (one_lt_exp_mul hd' hw) h
  constructor
  · have h4 : d - d' = (Complex.exp (w - z) - 1) * d' := by
      have : Complex.exp z * d = Complex.exp z * (Complex.exp (w - z) * d') := by
        rw [← mul_assoc, ← Complex.exp_add, add_sub_cancel]; exact h2
      rw [mul_left_cancel₀ (Complex.exp_ne_zero z) this]; ring
    have h6 : ‖w - z‖ ≤ ‖z‖ + ‖w‖ := by rw [add_comm]; exact norm_sub_le _ _
    by_cases h7 : ‖w - z‖ ≤ 1
    · rw [h4, norm_mul, hd', mul_one]
      have := Complex.norm_exp_sub_one_le h7
      linarith
    · have h8 : ‖d - d'‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hd, hd']; norm_num)
      push Not at h7
      linarith
  · rintro rfl
    have he0 : d ≠ 0 := norm_pos_iff.1 (by rw [hd]; exact one_pos)
    have h3 := Real.two_le_pi
    have him : ∀ z : ℂ, ‖z‖ ≤ 1 → -Real.pi < z.im ∧ z.im ≤ Real.pi := fun z hz => by
      have := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
      constructor <;> linarith [this.1, this.2]
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (him z hz1).1 (him z hz1).2 (him w hw1).1
      (him w hw1).2 (mul_right_cancel₀ he0 h2)

/-- **The multiplier inequality.**  Let `q` different rays of period `n` land at one point, with
multiplier `λ` of the `n`-th iterate.  Then `λ = exp β` with `q ‖β‖² ≤ 2π n log 2 · Re β`, where
`β` is the drift of one of the rays. -/
theorem multiplier_inequality {c : ℂ} (hc : c ∈ bounded) {n : ℕ} (hn : 0 < n) {ι : Type*}
    [Fintype ι] [Nonempty ι] {e : ι → ℂ} (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hper : ∀ i, e i ^ 2 ^ n = e i) {y : ℂ} (hy : ∀ i, Lands c (e i) y) :
    ∃ (i : ι) (β : ℂ), HasDrift c (e i) (n * Real.log 2) y β ∧
      Complex.exp β = deriv (orbit c n) y ∧
      Fintype.card ι * ‖β‖ ^ 2 ≤ 2 * Real.pi * (n * Real.log 2) * β.re := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hfix := (hy i₀).fixed hc (he i₀) (hper i₀)
  have hy0 := (hy i₀).escape_eq_zero hc (he i₀)
  have h1 := one_le_multiplier hc (he i₀) (hper i₀) hfix hy0 (hy i₀)
  have hlam0 : deriv (orbit c n) y ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
  choose H β hHd hHe hβ hdr using fun i => ray_log hc (he i) (hper i) hfix hy0 (hy i) hlam0
  set ell : ℝ := n * Real.log 2 with hell
  have hell0 : 0 < ell := mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
  set b := Real.log ‖deriv (orbit c n) y‖ with hb
  have hb0 : 0 ≤ b := Real.log_nonneg h1
  have hβre : ∀ i, (β i).re = b := fun i => by rw [hb, ← hβ i, Complex.norm_exp, Real.log_exp]
  have hpi := Real.pi_pos
  by_contra hcon
  push Not at hcon
  have hlt : ∀ i, 2 * Real.pi * ell * b < Fintype.card ι * ‖β i‖ ^ 2 := fun i => by
    have := hcon i (β i) ⟨H i, hHd i, hHe i, hdr i⟩ (hβ i); rwa [hβre i] at this
  set S := ∑ i, ‖β i‖ ^ 2 with hS
  set T := ∑ i, ‖β i‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hq : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hSgt : 2 * Real.pi * ell * b < S := by
    have h2 : ∑ _i : ι, 2 * Real.pi * ell * b < ∑ i, (Fintype.card ι : ℝ) * ‖β i‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h2
    exact lt_of_mul_lt_mul_left h2 hq.le
  -- a height below which everything is under control
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ∀ i j, i ≠ j → ρ ≤ ‖e i - e j‖ := by
    by_cases h : ∃ p : ι × ι, p.1 ≠ p.2
    · have hne : (Finset.univ.filter fun p : ι × ι => p.1 ≠ p.2).Nonempty := by
        obtain ⟨p, hp⟩ := h; exact ⟨p, by simpa using hp⟩
      obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : ι × ι => ‖e p.1 - e p.2‖) hne
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h' => ?_), fun i j hij =>
        hmin (i, j) (by simpa using hij)⟩
      exact (Finset.mem_filter.1 hp).2 (hinj h')
    · push Not at h
      exact ⟨1, one_pos, fun i j hij => absurd (h (i, j)) hij⟩
  set K := 2 * T + 4 * Real.pi * ell with hK
  have hK0 : 0 < K := by positivity
  set ε := (S - 2 * Real.pi * ell * b) / (2 * K) with hε
  have hε0 : 0 < ε := div_pos (sub_pos.2 hSgt) (by positivity)
  choose a₁ ha₁ using fun i => hdr i ε hε0
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, ∀ i, a₂ ≤ a₁ i := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty a₁, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  set a := min a₂ (min 0 (Real.log (ρ / 8))) - 1 with ha
  have haa : ∀ i, a ≤ a₁ i := fun i => by
    have := min_le_left a₂ (min 0 (Real.log (ρ / 8))); linarith [ha₂ i]
  have ha0 : a ≤ 0 := by
    have := (min_le_right a₂ (min 0 (Real.log (ρ / 8)))).trans (min_le_left _ _); linarith
  have haρ : Real.exp a < ρ / 8 := by
    have := (min_le_right a₂ (min 0 (Real.log (ρ / 8)))).trans (min_le_right _ _)
    calc Real.exp a < Real.exp (Real.log (ρ / 8)) := Real.exp_lt_exp.2 (by linarith)
      _ = _ := Real.exp_log (by positivity)
  choose C hC0 hC using fun i => drift hell0 hε0 (hHd i)
    (fun u hu hv => ha₁ i u (hu.trans (haa i)) hv) (by rw [hβre i]; exact hb0)
  set C' := ∑ i, C i with hC'
  have hCC : ∀ i, C i ≤ C' := fun i =>
    Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun i _ => hC0 i
  have hstrip : ∀ u : ℂ, u.im ∈ Icc (0 : ℝ) 1 → u ∈ strip := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hso : IsOpen strip := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hsm : ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 → 0 < (Complex.exp u).re ∧
      ‖Complex.exp u‖ < ρ / 8 ∧ ‖Complex.exp u‖ ≤ 1 := by
    intro u hu hv
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.exp_re]
      refine mul_pos (Real.exp_pos _) ?_
      have h1 := Real.one_sub_sq_div_two_le_cos (x := u.im)
      nlinarith [hv.1, hv.2]
    · rw [Complex.norm_exp]; exact (Real.exp_le_exp.2 hu).trans_lt haρ
    · rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (hu.trans ha0)
  have hpt : ∀ i j (u v : ℂ), u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 → v.re ≤ a →
      v.im ∈ Icc (0 : ℝ) 1 → Complex.exp (H i u) = Complex.exp (H j v) → i = j ∧ u = v := by
    intro i j u v hu hu' hv hv' h
    obtain ⟨p1, p2, p3⟩ := hsm u hu hu'
    obtain ⟨q1, q2, q3⟩ := hsm v hv hv'
    rw [hHe i u (hstrip u hu'), hHe j v (hstrip v hv')] at h
    obtain ⟨h2, h3⟩ := ray_separated hc (he i) (he j) p1 q1 p3 q3 (sub_left_inj.1 h)
    have hij : i = j := by
      by_contra hne
      have := hρ i j hne
      linarith
    refine ⟨hij, ?_⟩
    have h4 := h3 (by rw [hij])
    have h5 := Real.two_le_pi
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hu'.1]) (by linarith [hu'.2])
      (by linarith [hv'.1]) (by linarith [hv'.2]) h4
  -- the inequality over `N` periods
  have hmain : ∀ N : ℕ, 0 < N → N * (S - 2 * Real.pi * ell * b) / 2 ≤ 4 * Real.pi * ell * C' := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set R := Icc (a - N * ell) a ×ℂ Icc (0 : ℝ) 1 with hR
    have hla := length_area_sum (H := H) (H' := fun i => deriv (H i)) (a := a - N * ell) (b := a)
      (D := fun i => max (N * (‖β i‖ - ε)) 0) (m := Real.exp (-(C' + N * b + N * ε)))
      (M := Real.exp (C' + N * ε)) (by nlinarith) (fun i => le_max_right _ _) (Real.exp_pos _)
      (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hN0.le hb0, mul_pos hN0 hε0]))
      (fun i u hu => ((hHd i).differentiableAt (hso.mem_nhds (hstrip u hu.2))).hasDerivAt)
      (fun i => ((hHd i).deriv hso).continuousOn.mono fun u hu => hstrip u hu.2)
      (fun i u hu v hv h => (hpt i i u v hu.1.2 hu.2 hv.1.2 hv.2 h).2)
      (fun i j hij u hu v hv h => hij (hpt i j u v hu.1.2 hu.2 hv.1.2 hv.2 h).1)
      (fun i u hu => by
        have h2 := (hC i N).1 u hu
        rw [hβre i] at h2
        rw [Complex.norm_exp]
        exact ⟨Real.exp_le_exp.2 (by linarith [hCC i]), Real.exp_le_exp.2 (by linarith [hCC i])⟩)
      (fun i v hv => max_le ((hC i N).2 v hv) (norm_nonneg _))
    rw [Real.log_exp, Real.log_exp, sub_sub_cancel] at hla
    have h5 := drift_arith (fun i => norm_nonneg (β i)) hN0 hell0 hε0 hla
    rw [← hS, ← hT, ← hK] at h5
    have h4 : ε * K = (S - 2 * Real.pi * ell * b) / 2 := by rw [hε]; field_simp
    rw [h4] at h5
    linarith
  have hg : 0 < S - 2 * Real.pi * ell * b := sub_pos.2 hSgt
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.pi * ell * C' / ((S - 2 * Real.pi * ell * b) / 2))
  rw [div_lt_iff₀ (by positivity)] at hN
  have h2 := hmain (N + 1) (by omega)
  push_cast at h2
  linarith

end

section

/-- The image of a ray lands at the image of its landing point. -/
theorem Lands.iterate {c e y : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) (h : Lands c e y) (n : ℕ) :
    Lands c (e ^ 2 ^ n) (orbit c n y) := by
  have h1 := ((differentiable_orbit c n).continuous.tendsto y).comp h
  have h2 : Tendsto (fun s : ℝ => s / 2 ^ n) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s / 2 ^ n) (𝓝 0) (𝓝 (0 / 2 ^ n)) :=
        tendsto_id.div_const _
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : (0 : ℝ) < s := hs
      exact div_pos hs0 (by positivity)
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (0 : ℝ) < s := hs
  have h3 := ray_iterate hc he (ζ := ((s / 2 ^ n : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) n
  change orbit c n (ray c e ((s / 2 ^ n : ℝ) : ℂ)) = _
  rw [h3]
  congr 1
  push_cast; field_simp

theorem orbit_of_fixed {c y : ℂ} (h : y ^ 2 + c = y) (n : ℕ) : orbit c n y = y := by
  induction n with
  | zero => rfl
  | succ n ih => change orbit c n y ^ 2 + c = y; rw [ih, h]

theorem deriv_orbit_of_fixed {c y : ℂ} (h : y ^ 2 + c = y) (n : ℕ) :
    deriv (orbit c n) y = (2 * y) ^ n := by
  suffices h' : HasDerivAt (orbit c n) ((2 * y) ^ n) y from h'.deriv
  induction n with
  | zero => rw [pow_zero]; exact hasDerivAt_id y
  | succ n ih =>
    have h1 := (ih.pow 2).add_const c
    rw [orbit_of_fixed h] at h1
    refine h1.congr_deriv ?_
    rw [pow_succ]; push_cast; ring

/-- The iterated images of a direction of exact period `q` are different. -/
theorem directions_injective {e : ℂ} {q : ℕ} (hper : e ^ 2 ^ q = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ i ≠ e) :
    Function.Injective fun i : Fin q => e ^ 2 ^ (i : ℕ) := by
  have key : ∀ i j : ℕ, i < j → j < q → e ^ 2 ^ i ≠ e ^ 2 ^ j := by
    intro i j hij hj h
    have h1 := congrArg (fun z => z ^ 2 ^ (q - i)) h
    simp only [← pow_mul, ← pow_add] at h1
    rw [show i + (q - i) = q by omega, hper, show j + (q - i) = q + (j - i) by omega, pow_add,
      pow_mul, hper] at h1
    exact hmin (j - i) (by omega) (by omega) h1.symm
  intro i j h
  rcases lt_trichotomy (i : ℕ) j with h' | h' | h'
  · exact absurd h (key i j h' j.2)
  · exact Fin.ext h'
  · exact absurd h.symm (key j i h' i.2)

theorem norm_fixed_le {c y : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) : ‖y‖ ≤ 2 := by
  have hc2 : ‖c‖ ≤ 2 := CutpointSeparation.norm_le_two
    ((Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape c).2 hc)
  have h7 : ‖y‖ ^ 2 ≤ ‖y‖ + 2 := by
    calc ‖y‖ ^ 2 = ‖y - c‖ := by rw [← norm_pow]; congr 1; linear_combination hfix
      _ ≤ ‖y‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  nlinarith [norm_nonneg y]

end

section

/-- A continuous function on a connected set whose exponential stays close to `λ` hardly varies. -/
theorem log_near {A : Set ℂ} (hA : IsPreconnected A) {D : ℂ → ℂ} (hD : ContinuousOn D A) {lam : ℂ}
    (hlam : lam ≠ 0) {δ : ℝ} (hδ : δ ≤ 1 / 4) (h : ∀ u ∈ A, ‖Complex.exp (D u) / lam - 1‖ ≤ δ)
    {u v : ℂ} (hu : u ∈ A) (hv : v ∈ A) : ‖D u - D v‖ ≤ 3 * δ := by
  have hsl : ∀ u ∈ A, Complex.exp (D u) / lam ∈ Complex.slitPlane := fun u hu =>
    MandelbrotRays.mem_slitPlane_near ((h u hu).trans hδ)
  have h1 : ContinuousOn (fun u => D u - Complex.log (Complex.exp (D u) / lam)) A :=
    hD.sub (((Complex.continuous_exp.comp_continuousOn hD).div_const _).clog hsl)
  have h2 : ∀ u ∈ A, Complex.exp (D u - Complex.log (Complex.exp (D u) / lam)) = lam := by
    intro u hu
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hsl u hu))]
    field_simp
  have h3 : D u - Complex.log (Complex.exp (D u) / lam) =
      D v - Complex.log (Complex.exp (D v) / lam) := by
    have h4 := eq_of_exp_eq_one hA (g := fun w => D w - Complex.log (Complex.exp (D w) / lam) -
      (D v - Complex.log (Complex.exp (D v) / lam))) (h1.sub continuousOn_const)
      (fun w hw => by rw [Complex.exp_sub, h2 w hw, h2 v hv, div_self hlam]) hu hv
    simpa [sub_eq_zero] using h4
  have hlog : ∀ u ∈ A, ‖Complex.log (Complex.exp (D u) / lam)‖ ≤ 3 / 2 * δ := by
    intro u hu
    have h5 := Complex.norm_log_one_add_half_le_self (z := Complex.exp (D u) / lam - 1)
      ((h u hu).trans (hδ.trans (by norm_num)))
    rw [add_sub_cancel] at h5
    have := h u hu
    linarith
  have h6 : D u - D v = Complex.log (Complex.exp (D u) / lam) - Complex.log (Complex.exp (D v) / lam) := by
    linear_combination h3
  rw [h6]
  refine (norm_sub_le _ _).trans ?_
  linarith [hlog u hu, hlog v hv]

theorem strip_convex : Convex ℝ strip :=
  (convex_Ioo (-(1 / 4) : ℝ) (5 / 4)).linear_preimage Complex.imLm

theorem strip_isOpen : IsOpen strip := (isOpen_lt continuous_const Complex.continuous_im).inter
  (isOpen_lt Complex.continuous_im continuous_const)

theorem mem_strip_of_im {u : ℂ} (hu : u.im ∈ Icc (0 : ℝ) 1) : u ∈ strip :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem strip_shift {u : ℂ} (hu : u ∈ strip) (t : ℝ) : u + t ∈ strip := by
  simpa [strip] using hu

/-- The lower part of the closed strip. -/
def lower (a : ℝ) : Set ℂ := Iic a ×ℂ Icc (0 : ℝ) 1

theorem lower_isPreconnected (a : ℝ) : IsPreconnected (lower a) := by
  have h1 : Convex ℝ (lower a) := ((convex_Iic a).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  exact h1.isPreconnected

theorem HasDrift.unique {c e y β β' : ℂ} {ell : ℝ} (h : HasDrift c e ell y β)
    (h' : HasDrift c e ell y β') : β = β' := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', h2', h3'⟩ := h'
  have hconst : ∀ u ∈ strip, ∀ v ∈ strip, H u - H' u = H v - H' v := by
    intro u hu v hv
    have h4 := eq_of_exp_eq_one strip_convex.isPreconnected
      (g := fun w => H w - H' w - (H v - H' v))
      ((h1.continuousOn.sub h1'.continuousOn).sub continuousOn_const)
      (fun w hw => by
        have h5 : ∀ w ∈ strip, Complex.exp (H w - H' w) = 1 := fun w hw => by
          rw [Complex.exp_sub, h2 w hw, h2' w hw, div_self]
          rw [← h2 w hw]; exact Complex.exp_ne_zero _
        rw [Complex.exp_sub, h5 w hw, h5 v hv, div_one]) hu hv
    simpa [sub_eq_zero] using h4
  by_contra hne
  have hpos : 0 < ‖β - β'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨a, ha⟩ := h3 (‖β - β'‖ / 4) (by positivity)
  obtain ⟨a', ha'⟩ := h3' (‖β - β'‖ / 4) (by positivity)
  set u : ℂ := ((min a a' : ℝ) : ℂ) with hu
  have him : u.im ∈ Icc (0 : ℝ) 1 := by simp [hu]
  have k1 := ha u (by simp [hu]) him
  have k2 := ha' u (by simp [hu]) him
  have k3 := hconst _ (strip_shift (mem_strip_of_im him) ell) _ (mem_strip_of_im him)
  have k4 : β - β' = (H' (u + ell) - H' u - β') - (H (u + ell) - H u - β) := by
    linear_combination k3
  have k5 := norm_sub_le (H' (u + ell) - H' u - β') (H (u + ell) - H u - β)
  rw [← k4] at k5
  linarith

/-- At a fixed point the rays of one cycle have the same drift. -/
theorem HasDrift.square {c e y β : ℂ} {ell : ℝ} (hell : 0 < ell) (hc : c ∈ bounded)
    (he : ‖e‖ = 1) (hfix : y ^ 2 + c = y) (hy00 : y ≠ 0) (hy : Lands c e y)
    (h : HasDrift c e ell y β) : HasDrift c (e ^ 2) ell y β := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have hesc := hy.escape_eq_zero hc he
  have he2 : ‖e ^ 2‖ = 1 := by rw [norm_pow, he, one_pow]
  have hcos : ∀ u ∈ strip, 0 < (Complex.exp u).re := by
    intro u hu
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u.im)
    nlinarith [hu.1, hu.2]
  obtain ⟨H₁, k1, k2⟩ := exists_log_of_convex strip_convex strip_isOpen ⟨0, by simp [strip]⟩
    (f := fun u => ray c (e ^ 2) (Complex.exp u) - y)
    (((ray_differentiableOn hc he2).comp Complex.differentiable_exp.differentiableOn hcos).sub_const _)
    (fun u hu => sub_ne_zero.2 (psi_not_mem hc (one_lt_exp_mul he2 (hcos u hu)) hesc))
  refine ⟨H₁, k1, k2, fun ε hε => ?_⟩
  set L : ℝ := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  set D : ℂ → ℂ := fun u => H₁ (u + L) - H u with hD
  have hexpD : ∀ u ∈ strip, Complex.exp (D u) = ray c e (Complex.exp u) + y := by
    intro u hu
    have k3 := k2 _ (strip_shift hu L)
    have hne : ray c e (Complex.exp u) - y ≠ 0 := by
      rw [← h2 u hu]; exact Complex.exp_ne_zero _
    rw [hD]
    change Complex.exp (H₁ (u + L) - H u) = _
    rw [Complex.exp_sub, k3, h2 u hu, div_eq_iff hne]
    have e1 : Complex.exp (u + L) = 2 ^ 1 * Complex.exp u := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, hL, Real.exp_log (by norm_num)]
      push_cast; ring
    have k4 := ray_iterate hc he (hcos u hu) 1
    rw [pow_one, ← e1] at k4
    rw [← k4]
    change ray c e (Complex.exp u) ^ 2 + c - y = _
    linear_combination hfix
  have hlam : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy00
  set δ := min (1 / 4) (ε / 6) with hδ
  have hδ0 : 0 < δ := by positivity
  have hyn : 0 < ‖2 * y‖ := norm_pos_iff.2 hlam
  obtain ⟨a, ha⟩ := ray_sector_tendsto hc he hy (mul_pos hδ0 hyn)
  have hsub : ∀ b, lower b ⊆ strip := fun b u hu => mem_strip_of_im hu.2
  have hDc : ContinuousOn D strip :=
    (k1.continuousOn.comp (by fun_prop) fun u hu => strip_shift hu L).sub h1.continuousOn
  have hnear : ∀ u ∈ lower a, ‖Complex.exp (D u) / (2 * y) - 1‖ ≤ δ := by
    intro u hu
    rw [hexpD u (hsub a hu)]
    have e1 : (ray c e (Complex.exp u) + y) / (2 * y) - 1 =
        (ray c e (Complex.exp u) - y) / (2 * y) := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ hyn]
    exact (ha u hu.1 hu.2).le
  obtain ⟨a', ha'⟩ := h3 (ε / 2) (half_pos hε)
  refine ⟨min a a' - ell - 1, fun u hu hv => ?_⟩
  set v : ℂ := u - L with hv'
  have hvre : v.re = u.re - L := by simp [hv']
  have hvim : v.im = u.im := by simp [hv']
  have m1 := min_le_left a a'
  have m2 := min_le_right a a'
  have hv1 : v ∈ lower a := ⟨by change v.re ≤ a; linarith, by change v.im ∈ Icc (0 : ℝ) 1; rw [hvim]; exact hv⟩
  have hv2 : v + ell ∈ lower a := by
    refine ⟨?_, ?_⟩
    · change (v + ell).re ≤ a
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    · change (v + ell).im ∈ Icc (0 : ℝ) 1
      rw [Complex.add_im, Complex.ofReal_im, add_zero, hvim]; exact hv
  have k5 := log_near (lower_isPreconnected a) (hDc.mono (hsub a)) hlam (min_le_left _ _) hnear
    hv2 hv1
  have k6 := ha' v (by linarith) (by rw [hvim]; exact hv)
  have e1 : H₁ (u + ell) - H₁ u - β = (D (v + ell) - D v) + (H (v + ell) - H v - β) := by
    simp only [hD]
    rw [show v + ell + L = u + ell by rw [hv']; ring, show v + L = u by rw [hv']; ring]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have : δ ≤ ε / 6 := min_le_right _ _
  linarith

theorem HasDrift.iterate {c e y β : ℂ} {ell : ℝ} (hell : 0 < ell) (hc : c ∈ bounded)
    (he : ‖e‖ = 1) (hfix : y ^ 2 + c = y) (hy00 : y ≠ 0) (hy : Lands c e y)
    (h : HasDrift c e ell y β) (i : ℕ) : HasDrift c (e ^ 2 ^ i) ell y β := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ, pow_mul]
    refine ih.square hell hc (by rw [norm_pow, he, one_pow]) hfix hy00 ?_
    have := hy.iterate hc he i
    rwa [orbit_of_fixed hfix] at this

end

section

/-- Near a point the iterates of all nearby parameters are close to one linear map. -/
theorem near_linear (c₀ y₀ : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ c z w : ℂ, ‖c - c₀‖ < r → ‖z - y₀‖ < r → ‖w - y₀‖ < r →
      ‖orbit c n z - orbit c n w - (z - w) * deriv (orbit c₀ n) y₀‖ ≤ δ * ‖z - w‖ := by
  set F : ℂ × ℂ → ℂ := fun p => orbit p.1 n p.2 with hF
  have hs : HasStrictFDerivAt F (fderiv ℂ F (c₀, y₀)) (c₀, y₀) :=
    (contDiff_orbit n).contDiffAt.hasStrictFDerivAt one_ne_zero
  have hpart : ∀ h : ℂ, fderiv ℂ F (c₀, y₀) (0, h) = h * deriv (orbit c₀ n) y₀ := by
    have h1 : HasFDerivAt (fun z : ℂ => F (c₀, z))
        ((fderiv ℂ F (c₀, y₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) y₀ :=
      hs.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right c₀ y₀)
    have h2 := h1.hasDerivAt.deriv
    intro h
    change deriv (orbit c₀ n) y₀ = _ at h2
    rw [h2]
    have h3 : ((0 : ℂ), h) = h • ((0 : ℂ), (1 : ℂ)) := by simp
    rw [h3, map_smul, smul_eq_mul]
    simp
  have hb := (hasStrictFDerivAt_iff_isLittleO.1 hs).def hδ
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨r, hr, fun c z w hc hz hw => ?_⟩
  have h1 := @hb ((c, z), (c, w)) (by
    simp only [dist_eq_norm]
    exact max_lt (max_lt hc hz) (max_lt hc hw))
  simp only [Prod.mk_sub_mk, sub_self] at h1
  rw [hpart] at h1
  simp only [hF] at h1
  have h2 : ‖((0 : ℂ), z - w)‖ = ‖z - w‖ := by simp [Prod.norm_def]
  rwa [h2] at h1

/-- Rays converge uniformly on compact ranges of heights when the parameter converges. -/
theorem ray_close {c₀ e : ℂ} (hc₀ : c₀ ∈ bounded) (he : ‖e‖ = 1) {a b : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ c in 𝓝[bounded] c₀, ∀ s ∈ Icc a b, ‖ray c e s - ray c₀ e s‖ < ε := by
  rw [eventually_nhdsWithin_iff]
  have := isCompact_Icc (a := a) (b := b) |>.eventually_forall_of_forall_eventually (x₀ := c₀)
    (P := fun c s => c ∈ bounded → ‖ray c e s - ray c₀ e s‖ < ε) ?_
  · filter_upwards [this] with c hc hcb s hs using hc s hs hcb
  · intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hre : 0 < ((s : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hs0
    have h1 := psi_tendsto hc₀ (one_lt_exp_mul he hre)
    have h2 := h1.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    rw [eventually_inf_principal] at h2
    have h3 : Tendsto (fun p : ℂ × ℝ => (p.1, Complex.exp (p.2 : ℂ) * e)) (𝓝 (c₀, s))
        (𝓝 (c₀, Complex.exp (s : ℂ) * e)) := by
      have : Continuous fun p : ℂ × ℝ => (p.1, Complex.exp (p.2 : ℂ) * e) := by fun_prop
      exact this.tendsto (c₀, s)
    have h4 := h3.eventually h2
    have h5 : ContinuousAt (fun p : ℂ × ℝ => ray c₀ e p.2) (c₀, s) := by
      have h6 := ((ray_differentiableOn hc₀ he).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).continuousAt
      exact ContinuousAt.comp (f := fun p : ℂ × ℝ => (p.2 : ℂ)) (g := ray c₀ e) h6 (by fun_prop)
    have h6 := h5.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [h4, h6] with p h7 h8 hp
    have h9 : ‖ray p.1 e p.2 - ray c₀ e s‖ < ε / 2 := mem_ball_iff_norm.1 (h7 hp)
    have h10 : ‖ray c₀ e p.2 - ray c₀ e s‖ < ε / 2 := mem_ball_iff_norm.1 h8
    have h11 := norm_sub_le_norm_sub_add_norm_sub (ray p.1 e p.2) (ray c₀ e s) (ray c₀ e p.2)
    rw [norm_sub_rev (ray c₀ e s)] at h11
    linarith

/-- Real numbers as points of the strip. -/
theorem ofReal_mem_strip (t : ℝ) : (t : ℂ) ∈ strip := by simp [strip]

theorem exp_ofReal_ray (c e : ℂ) (t : ℝ) :
    ray c e (Complex.exp (t : ℂ)) = ray c e ((Real.exp t : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]

/-- **The drift is a continuous function of the parameter** as long as the landing point is
repelling. -/
theorem drift_continuous {c₀ e y₀ β₀ : ℂ} (hc₀ : c₀ ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n)
    (hper : e ^ 2 ^ n = e) (hy₀ : Lands c₀ e y₀) (hl : 1 < ‖deriv (orbit c₀ n) y₀‖)
    (hβ₀ : HasDrift c₀ e (n * Real.log 2) y₀ β₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝[bounded] c₀, ∀ y β, Lands c e y → HasDrift c e (n * Real.log 2) y β →
      ‖β - β₀‖ ≤ η := by
  set ell : ℝ := n * Real.log 2 with hell
  have hell0 : 0 < ell := mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
  have hexpell : Real.exp ell = 2 ^ n := by
    rw [hell, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  set lam := deriv (orbit c₀ n) y₀ with hlam
  have hlam0 : lam ≠ 0 := norm_pos_iff.1 (one_pos.trans hl)
  have hl0 : 0 < ‖lam‖ := one_pos.trans hl
  set δ := min (1 / 4) (η / 13) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : 13 * δ ≤ η := by have := min_le_right (1 / 4) (η / 13); linarith
  obtain ⟨r, hr0, hlin⟩ := near_linear c₀ y₀ n (mul_pos hδ0 hl0)
  obtain ⟨x, hx0, hx⟩ := landing_uniform hc₀ he hn hper hy₀ hl hr0
  have hc₀near : ∀ᶠ c in 𝓝[bounded] c₀, ‖c - c₀‖ < r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.mem_of_superset (Metric.ball_mem_nhds c₀ hr0) fun c hc => mem_ball_iff_norm.1 hc)
  have hynear := landing_stable hc₀ he hn hper hy₀ hl hr0
  -- the height at which parameters are compared
  set a : ℝ := Real.log x - ell with ha
  have haexp : ∀ t : ℝ, t ≤ a → 0 < Real.exp t ∧ Real.exp t ≤ x ∧ Real.exp (t + ell) ≤ x := by
    intro t ht
    refine ⟨Real.exp_pos _, ?_, ?_⟩
    · rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 (by linarith)
  set A : Set ℂ := Iic a ×ℂ {(0 : ℝ)} with hA
  have hAp : IsPreconnected A := by
    have h1 : Convex ℝ A := ((convex_Iic a).linear_preimage Complex.reLm).inter
      ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm)
    exact h1.isPreconnected
  have hAr : ∀ u ∈ A, ∃ t : ℝ, t ≤ a ∧ u = t := fun u hu =>
    ⟨u.re, hu.1, by apply Complex.ext <;> simp [show u.im = 0 from hu.2]⟩
  have hmemA : ∀ t : ℝ, t ≤ a → (t : ℂ) ∈ A := fun t ht => by
    rw [hA, Complex.mem_reProdIm]; simpa using ht
  -- for one parameter: the drift can be read off at the height `a`
  have hone : ∀ c, c ∈ bounded → ‖c - c₀‖ < r → (∀ s : ℝ, 0 < s → s ≤ x → ‖ray c e s - y₀‖ < r) →
      ∀ y β, Lands c e y → ‖y - y₀‖ < r → ∀ H : ℂ → ℂ, DifferentiableOn ℂ H strip →
      (∀ u ∈ strip, Complex.exp (H u) = ray c e (Complex.exp u) - y) →
      (∀ ε > 0, ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 →
        ‖H (u + ell) - H u - β‖ ≤ ε) → ‖H (a + ell) - H a - β‖ ≤ 4 * δ := by
    intro c hc hcr hs y β hy hyr H h1 h2 h3
    have hfix := hy.fixed hc he hper
    have hcont : ContinuousOn (fun u => H (u + ell) - H u) strip :=
      (h1.continuousOn.comp (by fun_prop) fun u hu => strip_shift hu ell).sub h1.continuousOn
    have hAs : A ⊆ strip := by
      intro u hu
      obtain ⟨t, -, rfl⟩ := hAr u hu
      exact ofReal_mem_strip t
    have hnear : ∀ u ∈ A, ‖Complex.exp (H (u + ell) - H u) / lam - 1‖ ≤ δ := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := hAr u hu
      obtain ⟨p1, p2, p3⟩ := haexp t ht
      have k1 := h2 _ (ofReal_mem_strip t)
      have k2 := h2 _ (strip_shift (ofReal_mem_strip t) ell)
      rw [exp_ofReal_ray] at k1
      rw [← Complex.ofReal_add, exp_ofReal_ray] at k2
      have k3 : orbit c n (ray c e ((Real.exp t : ℝ) : ℂ)) = ray c e ((Real.exp (t + ell) : ℝ) : ℂ) := by
        rw [ray_periodic hc he hper (by rw [Complex.ofReal_re]; exact p1), Real.exp_add, hexpell]
        congr 1; push_cast; ring
      have hne : ray c e ((Real.exp t : ℝ) : ℂ) - y ≠ 0 := by
        rw [← k1]; exact Complex.exp_ne_zero _
      have k4 := hlin c _ y hcr (hs _ p1 p2) hyr
      rw [k3, hfix] at k4
      rw [← Complex.ofReal_add, Complex.exp_sub, k1, k2]
      have e1 : (ray c e ((Real.exp (t + ell) : ℝ) : ℂ) - y) / (ray c e ((Real.exp t : ℝ) : ℂ) - y) /
          lam - 1 = (ray c e ((Real.exp (t + ell) : ℝ) : ℂ) - y -
            (ray c e ((Real.exp t : ℝ) : ℂ) - y) * lam) /
            ((ray c e ((Real.exp t : ℝ) : ℂ) - y) * lam) := by field_simp
      rw [e1, norm_div, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.2 hne) hl0)]
      linarith
    obtain ⟨a', ha'⟩ := h3 δ hδ0
    have k5 := ha' ((min a a' : ℝ) : ℂ) (by simp) (by simp)
    have k6 := log_near hAp (hcont.mono hAs) hlam0 hδ4 hnear (hmemA a le_rfl)
      (hmemA _ (min_le_left a a'))
    have e1 : H (a + ell) - H a - β = ((H (a + ell) - H a) -
        (H (((min a a' : ℝ) : ℂ) + ell) - H ((min a a' : ℝ) : ℂ))) +
        (H (((min a a' : ℝ) : ℂ) + ell) - H ((min a a' : ℝ) : ℂ) - β) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  obtain ⟨H₀, k1, k2, k3⟩ := hβ₀
  have hesc₀ := hy₀.escape_eq_zero hc₀ he
  have hbase := hone c₀ hc₀ (by simpa using hr0) (hx.self_of_nhdsWithin hc₀) y₀ β₀ hy₀
    (by simpa using hr0) H₀ k1 k2 k3
  -- on a compact range of heights the ray stays away from the landing point
  set B : Set ℂ := Icc a (a + ell) ×ℂ {(0 : ℝ)} with hB
  have hBp : IsPreconnected B := by
    have h1 : Convex ℝ B := ((convex_Icc a (a + ell)).linear_preimage Complex.reLm).inter
      ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm)
    exact h1.isPreconnected
  have hBr : ∀ u ∈ B, ∃ t : ℝ, t ∈ Icc a (a + ell) ∧ u = t := fun u hu =>
    ⟨u.re, hu.1, by apply Complex.ext <;> simp [show u.im = 0 from hu.2]⟩
  have hmemB : ∀ t : ℝ, t ∈ Icc a (a + ell) → (t : ℂ) ∈ B := fun t ht => by
    rw [hB, Complex.mem_reProdIm]; simpa using ht
  have hBs : B ⊆ strip := by
    intro u hu
    obtain ⟨t, -, rfl⟩ := hBr u hu
    exact ofReal_mem_strip t
  have hBc : IsCompact B := isCompact_Icc.reProdIm isCompact_singleton
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ > 0, ∀ u ∈ B, μ ≤ ‖ray c₀ e (Complex.exp u) - y₀‖ := by
    obtain ⟨u, hu, hmin⟩ := hBc.exists_isMinOn ⟨a, hmemB a ⟨le_rfl, by linarith⟩⟩
      ((Complex.continuous_exp.comp_continuousOn (k1.continuousOn.mono hBs)).norm)
    refine ⟨‖Complex.exp (H₀ u)‖, norm_pos_iff.2 (Complex.exp_ne_zero _), fun v hv => ?_⟩
    rw [← k2 v (hBs hv)]; exact hmin hv
  have hμδ : 0 < μ * δ / 2 := by positivity
  filter_upwards [hx, hc₀near, landing_stable hc₀ he hn hper hy₀ hl (lt_min hr0 hμδ),
    ray_close hc₀ he (a := Real.exp a) (b := Real.exp (a + ell)) (Real.exp_pos _) hμδ,
    self_mem_nhdsWithin] with c m1 m2 ⟨y', m3, m3'⟩ m4 hc y β hy ⟨H, h1, h2, h3⟩
  obtain rfl : y' = y := m3'.unique hy
  have hthis := hone c hc m2 m1 y' β hy (m3.trans_le (min_le_left _ _)) H h1 h2 h3
  have hnear : ∀ u ∈ B, ‖Complex.exp (H u - H₀ u) / 1 - 1‖ ≤ δ := by
    intro u hu
    have q1 := hμ u hu
    have q2 := k2 u (hBs hu)
    have q3 := h2 u (hBs hu)
    obtain ⟨t, ht, rfl⟩ := hBr u hu
    have q4 := m4 (Real.exp t) ⟨Real.exp_le_exp.2 ht.1, Real.exp_le_exp.2 ht.2⟩
    rw [exp_ofReal_ray] at q1 q2 q3
    have hne : ray c₀ e ((Real.exp t : ℝ) : ℂ) - y₀ ≠ 0 := by
      rw [← q2]; exact Complex.exp_ne_zero _
    rw [Complex.exp_sub, q2, q3, div_one, div_sub_one hne, norm_div,
      div_le_iff₀ (norm_pos_iff.2 hne)]
    have q5 : ray c e ((Real.exp t : ℝ) : ℂ) - y' - (ray c₀ e ((Real.exp t : ℝ) : ℂ) - y₀) =
        (ray c e ((Real.exp t : ℝ) : ℂ) - ray c₀ e ((Real.exp t : ℝ) : ℂ)) - (y' - y₀) := by ring
    rw [q5]
    refine (norm_sub_le _ _).trans ?_
    have q6 := m3.trans_le (min_le_right r (μ * δ / 2))
    nlinarith
  have k6 := log_near hBp ((h1.continuousOn.sub k1.continuousOn).mono hBs) one_ne_zero hδ4 hnear
    (hmemB (a + ell) ⟨by linarith, le_rfl⟩) (hmemB a ⟨le_rfl, by linarith⟩)
  simp only [Pi.sub_apply] at k6
  rw [Complex.ofReal_add] at k6
  have e1 : β - β₀ = ((H (a + ell) - H₀ (a + ell)) - (H a - H₀ a)) +
      ((H₀ (a + ell) - H₀ a - β₀) - (H (a + ell) - H a - β)) := by ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have k7 := norm_sub_le (H₀ (a + ell) - H₀ a - β₀) (H (a + ell) - H a - β)
  linarith

end

section

/-- A periodic ray has a drift at its landing point. -/
theorem exists_drift {c e y : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {n : ℕ}
    (hper : e ^ 2 ^ n = e) (hy : Lands c e y) :
    ∃ β, HasDrift c e (n * Real.log 2) y β ∧ Complex.exp β = deriv (orbit c n) y := by
  have hfix := hy.fixed hc he hper
  have hy0 := hy.escape_eq_zero hc he
  have h1 := one_le_multiplier hc he hper hfix hy0 hy
  obtain ⟨H, β, h2, h3, h4, h5⟩ := ray_log hc he hper hfix hy0 hy
    (norm_pos_iff.1 (one_pos.trans_le h1))
  exact ⟨β, ⟨H, h2, h3, h5⟩, h4⟩

/-- A multiplier that satisfies the inequality for `q` rays is close to a root of unity. -/
theorem root_estimate {c y β : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) {q : ℕ} (hq : 0 < q)
    (h1 : Complex.exp β = (2 * y) ^ q)
    (h2 : q * ‖β‖ ^ 2 ≤ 2 * Real.pi * (q * Real.log 2) * β.re) :
    (2 * y / Complex.exp (β / q)) ^ q = 1 ∧ ‖2 * y - 2 * y / Complex.exp (β / q)‖ ≤ 25 / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set t := ‖β‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have htle : t ≤ 6 := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have h3 := Complex.re_le_norm β
      have h4 : q * t ^ 2 ≤ q * (2 * Real.pi * Real.log 2 * t) := by
        calc q * t ^ 2 ≤ 2 * Real.pi * (q * Real.log 2) * β.re := h2
          _ ≤ 2 * Real.pi * (q * Real.log 2) * t := by gcongr
          _ = _ := by ring
      have h5 : t ^ 2 ≤ 2 * Real.pi * Real.log 2 * t := le_of_mul_le_mul_left h4 hq0
      have h6 : t ≤ 2 * Real.pi * Real.log 2 := by
        apply le_of_mul_le_mul_right _ h; rw [← sq]; exact h5
      nlinarith
  have hexp : Complex.exp (β / q) ≠ 0 := Complex.exp_ne_zero _
  have hpow : Complex.exp (β / q) ^ q = (2 * y) ^ q := by
    rw [← Complex.exp_nat_mul, ← h1]
    congr 1
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  set ω := 2 * y / Complex.exp (β / q) with hω
  have hωq : ω ^ q = 1 := by
    rw [div_pow, hpow, div_self]
    rw [← hpow]; exact pow_ne_zero _ hexp
  refine ⟨hωq, ?_⟩
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωq hq.ne'
  have e1 : 2 * y - ω = ω * (Complex.exp (β / q) - 1) := by
    rw [hω]; field_simp
  rw [e1, norm_mul, hω1, one_mul]
  have h3 : ‖β / q‖ = t / q := by rw [norm_div, Complex.norm_natCast]
  by_cases h4 : 6 ≤ q
  · have h5 : (6 : ℝ) ≤ q := by exact_mod_cast h4
    have h6 := Complex.norm_exp_sub_one_le (x := β / q) (by
      rw [h3, div_le_one hq0]; linarith)
    rw [h3] at h6
    refine h6.trans ?_
    rw [← mul_div_assoc]
    gcongr
    linarith
  · -- for small `q` a crude bound suffices
    have h5 : (q : ℝ) ≤ 5 := by exact_mod_cast (by omega : q ≤ 5)
    have hyn := norm_fixed_le hc hfix
    have h6 : ‖ω * (Complex.exp (β / q) - 1)‖ ≤ 5 := by
      rw [← e1]
      refine (norm_sub_le _ _).trans ?_
      rw [hω1, norm_mul, Complex.norm_ofNat]; linarith
    rw [norm_mul, hω1, one_mul] at h6
    refine h6.trans ?_
    rw [le_div_iff₀ hq0]; linarith

/-- **The multiplier at the root of a limb.**  If a ray of exact period `q` lands at a fixed
point `y`, let `β` be its drift.  Then `ω = 2 y / exp (β / q)` is a `q`-th root of unity, and the
multiplier `2 y` is within `25 / q` of it. -/
theorem multiplier_near_root {c e y β : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) {q : ℕ}
    (hq : 0 < q) (he : ‖e‖ = 1) (hper : e ^ 2 ^ q = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ i ≠ e) (hy : Lands c e y)
    (hβ : HasDrift c e (q * Real.log 2) y β) :
    (2 * y / Complex.exp (β / q)) ^ q = 1 ∧ ‖2 * y - 2 * y / Complex.exp (β / q)‖ ≤ 25 / q := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hell : 0 < q * Real.log 2 := mul_pos (by exact_mod_cast hq) (Real.log_pos (by norm_num))
  have hy00 : y ≠ 0 := by
    rintro rfl
    have h1 := one_le_multiplier hc he hper (hy.fixed hc he hper) (hy.escape_eq_zero hc he) hy
    rw [deriv_orbit_of_fixed hfix, mul_zero, zero_pow hq.ne', norm_zero] at h1
    linarith
  obtain ⟨i, β', h0, h1, h2⟩ := multiplier_inequality hc hq (e := fun i : Fin q => e ^ 2 ^ (i : ℕ))
    (fun i => by rw [norm_pow, he, one_pow]) (directions_injective hper hmin)
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, hper])
    (fun i => by
      have := hy.iterate hc he (i : ℕ)
      rwa [orbit_of_fixed hfix] at this)
  rw [deriv_orbit_of_fixed hfix] at h1
  rw [Fintype.card_fin] at h2
  obtain rfl := h0.unique (hβ.iterate hell hc he hfix hy00 hy i)
  exact root_estimate hc hfix hq h1 h2

/-- The point of the main cardioid where the attracting fixed point has multiplier `ω`. -/
noncomputable def cardioid (ω : ℂ) : ℂ := ω / 2 - ω ^ 2 / 4

theorem dist_cardioid {c y ω : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) {q : ℕ} (hq : 0 < q)
    (h1 : ω ^ q = 1) (h2 : ‖2 * y - ω‖ ≤ 25 / q) : ‖c - cardioid ω‖ ≤ 44 / q := by
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hq.ne'
  have hyn := norm_fixed_le hc hfix
  have e1 : c - cardioid ω = (2 * y - ω) * (1 / 2 - (2 * y + ω) / 4) := by
    rw [cardioid]; linear_combination hfix
  have h3 : ‖(1 / 2 - (2 * y + ω) / 4 : ℂ)‖ ≤ 7 / 4 := by
    refine (norm_sub_le _ _).trans ?_
    have h4 : ‖2 * y + ω‖ ≤ 5 := (norm_add_le _ _).trans (by
      rw [hω1, norm_mul, Complex.norm_ofNat]; linarith)
    rw [norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_one]
    linarith
  rw [e1, norm_mul]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc _ ≤ 25 / (q : ℝ) * (7 / 4) := by gcongr
    _ ≤ 44 / (q : ℝ) := by
      rw [div_mul_eq_mul_div]; gcongr; norm_num

/-- **Limbs of large period are close to the main cardioid.**  Let `c` be a parameter of the
Mandelbrot set for which some ray of exact period `q` lands at a fixed point.  Then `c` is within
`44 / q` of the point of the main cardioid given by a `q`-th root of unity. -/
theorem limb_near_cardioid {c e y : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) {q : ℕ}
    (hq : 0 < q) (he : ‖e‖ = 1) (hper : e ^ 2 ^ q = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ i ≠ e) (hy : Lands c e y) :
    ∃ ω : ℂ, ω ^ q = 1 ∧ ‖c - cardioid ω‖ ≤ 44 / q := by
  obtain ⟨β, hβ, -⟩ := exists_drift hc he hper hy
  obtain ⟨h1, h2⟩ := multiplier_near_root hc hfix hq he hper hmin hy hβ
  exact ⟨_, h1, dist_cardioid hc hfix hq h1 h2⟩

/-- **The limbs shrink.**  Let `S` be a connected set of parameters of the Mandelbrot set for which
the ray in one direction of exact period `q` lands at a repelling fixed point.  Then `S` has
diameter at most `88 / q`. -/
theorem limb_diameter {S : Set ℂ} (hS : IsPreconnected S) (hSM : S ⊆ bounded) {e : ℂ} {q : ℕ}
    (hq : 0 < q) (he : ‖e‖ = 1) (hper : e ^ 2 ^ q = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ i ≠ e)
    (h : ∀ c ∈ S, ∃ y, y ^ 2 + c = y ∧ 1 < ‖2 * y‖ ∧ Lands c e y) {c c' : ℂ} (hc : c ∈ S)
    (hc' : c' ∈ S) : ‖c - c'‖ ≤ 88 / q := by
  classical
  have h' : ∀ c, ∃ p : ℂ × ℂ, c ∈ S → p.1 ^ 2 + c = p.1 ∧ 1 < ‖2 * p.1‖ ∧ Lands c e p.1 ∧
      HasDrift c e (q * Real.log 2) p.1 p.2 := by
    intro c
    by_cases hcS : c ∈ S
    · obtain ⟨y, h1, h2, h3⟩ := h c hcS
      obtain ⟨β, hβ, -⟩ := exists_drift (hSM hcS) he hper h3
      exact ⟨(y, β), fun _ => ⟨h1, h2, h3, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hcS⟩
  choose p hp using h'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set ω : ℂ → ℂ := fun c => 2 * (p c).1 / Complex.exp ((p c).2 / q) with hω
  have hroot : ∀ c ∈ S, ω c ^ q = 1 ∧ ‖2 * (p c).1 - ω c‖ ≤ 25 / q := fun c hcS =>
    multiplier_near_root (hSM hcS) (hp c hcS).1 hq he hper hmin (hp c hcS).2.2.1 (hp c hcS).2.2.2
  have hlam : ∀ c ∈ S, 1 < ‖deriv (orbit c q) (p c).1‖ := fun c hcS => by
    rw [deriv_orbit_of_fixed (hp c hcS).1, norm_pow]
    exact one_lt_pow₀ (hp c hcS).2.1 hq.ne'
  have hcont : ContinuousOn ω S := by
    intro c₀ h₀
    have k1 : Tendsto (fun c => (p c).1) (𝓝[S] c₀) (𝓝 (p c₀).1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have := (landing_stable (hSM h₀) he hq hper (hp c₀ h₀).2.2.1 (hlam c₀ h₀) hε).filter_mono
        (nhdsWithin_mono c₀ hSM)
      filter_upwards [this, self_mem_nhdsWithin] with c ⟨y, hy, hy'⟩ hcS
      rw [dist_eq_norm, ← hy'.unique (hp c hcS).2.2.1]; exact hy
    have k2 : Tendsto (fun c => (p c).2) (𝓝[S] c₀) (𝓝 (p c₀).2) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have := (drift_continuous (hSM h₀) he hq hper (hp c₀ h₀).2.2.1 (hlam c₀ h₀)
        (hp c₀ h₀).2.2.2 (half_pos hε)).filter_mono (nhdsWithin_mono c₀ hSM)
      filter_upwards [this, self_mem_nhdsWithin] with c h1 hcS
      rw [dist_eq_norm]
      exact (h1 _ _ (hp c hcS).2.2.1 (hp c hcS).2.2.2).trans_lt (half_lt_self hε)
    exact (k1.const_mul 2).div ((Complex.continuous_exp.tendsto _).comp (k2.div_const _))
      (Complex.exp_ne_zero _)
  have hfin : {z : ℂ | z ^ q = 1}.Finite := by
    refine (Polynomial.nthRoots q (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots hq] using hz
  have hconst : ω c = ω c' := hS.constant_of_mapsTo hfin.isDiscrete hcont (fun z hz => (hroot z hz).1) hc hc'
  have k1 := dist_cardioid (hSM hc) (hp c hc).1 hq (hroot c hc).1 (hroot c hc).2
  have k2 := dist_cardioid (hSM hc') (hp c' hc').1 hq (hroot c' hc').1 (hroot c' hc').2
  rw [hconst] at k1
  have k3 := norm_sub_le_norm_sub_add_norm_sub c (cardioid (ω c')) c'
  rw [norm_sub_rev (cardioid _)] at k3
  calc _ ≤ 44 / (q : ℝ) + 44 / q := by linarith
    _ = 88 / q := by ring

end

end RayLanding
