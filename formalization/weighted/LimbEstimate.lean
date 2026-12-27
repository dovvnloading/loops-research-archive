import FirstMandelbrotCut

/-!
# Limbs of large period lie close to the main cardioid

1. `ray_log`: the logarithm of a periodic ray, seen from its landing point, moves by almost the
   same amount `β` over each period, and `exp β` is the multiplier there.
2. `length_area_sum`: the length-area estimate for several rays at once.  Rays with different
   directions are disjoint, so their areas add up.
3. `multiplier_inequality`: if `q` different rays of period `n` land at one point, then its
   multiplier is `exp β` with `q ‖β‖² ≤ 2π n log 2 · Re β`.
4. `multiplier_near_root` and `limb_near_cardioid`: so if a ray of exact period `q` lands at a
   fixed point, the multiplier of that point is within `25 / q` of a root of unity, and the
   parameter is within `44 / q` of the main cardioid.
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
    obtain ⟨a, ha⟩ := ray_sector_tendsto hc he hper hfix hy0 hy hε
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
multiplier `λ` of the `n`-th iterate.  Then `λ = exp β` with `q ‖β‖² ≤ 2π n log 2 · Re β`. -/
theorem multiplier_inequality {c : ℂ} (hc : c ∈ bounded) {n : ℕ} (hn : 0 < n) {ι : Type*}
    [Fintype ι] [Nonempty ι] {e : ι → ℂ} (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hper : ∀ i, e i ^ 2 ^ n = e i) {y : ℂ} (hy : ∀ i, Lands c (e i) y) :
    ∃ β : ℂ, Complex.exp β = deriv (orbit c n) y ∧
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
    have := hcon (β i) (hβ i); rwa [hβre i] at this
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

/-- **The multiplier at the root of a limb.**  If a ray of exact period `q` lands at a fixed
point, then the multiplier `2 y` of that point is within `25 / q` of a `q`-th root of unity. -/
theorem multiplier_near_root {c e y : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) {q : ℕ}
    (hq : 0 < q) (he : ‖e‖ = 1) (hper : e ^ 2 ^ q = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ i ≠ e) (hy : Lands c e y) :
    ∃ ω : ℂ, ω ^ q = 1 ∧ ‖2 * y - ω‖ ≤ 25 / q := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨β, h1, h2⟩ := multiplier_inequality hc hq (e := fun i : Fin q => e ^ 2 ^ (i : ℕ))
    (fun i => by rw [norm_pow, he, one_pow]) (directions_injective hper hmin)
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, hper])
    (fun i => by
      have := hy.iterate hc he (i : ℕ)
      rwa [orbit_of_fixed hfix] at this)
  rw [deriv_orbit_of_fixed hfix] at h1
  rw [Fintype.card_fin] at h2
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
  refine ⟨2 * y / Complex.exp (β / q), ?_, ?_⟩
  · rw [div_pow, hpow, div_self]
    rw [← hpow]; exact pow_ne_zero _ hexp
  · -- the root of unity has modulus one
    set ω := 2 * y / Complex.exp (β / q) with hω
    have hωq : ω ^ q = 1 := by
      rw [div_pow, hpow, div_self]
      rw [← hpow]; exact pow_ne_zero _ hexp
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

/-- The point of the main cardioid where the attracting fixed point has multiplier `ω`. -/
noncomputable def cardioid (ω : ℂ) : ℂ := ω / 2 - ω ^ 2 / 4

/-- **Limbs of large period are close to the main cardioid.**  Let `c` be a parameter of the Mandelbrot set for which some ray of
exact period `q` lands at a fixed point.  Then `c` is within `44 / q` of the point of the main
cardioid given by a `q`-th root of unity. -/
theorem limb_near_cardioid {c e y : ℂ} (hc : c ∈ bounded) (hfix : y ^ 2 + c = y) {q : ℕ}
    (hq : 0 < q) (he : ‖e‖ = 1) (hper : e ^ 2 ^ q = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ i ≠ e) (hy : Lands c e y) :
    ∃ ω : ℂ, ω ^ q = 1 ∧ ‖c - cardioid ω‖ ≤ 44 / q := by
  obtain ⟨ω, h1, h2⟩ := multiplier_near_root hc hfix hq he hper hmin hy
  refine ⟨ω, h1, ?_⟩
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

end

end RayLanding
