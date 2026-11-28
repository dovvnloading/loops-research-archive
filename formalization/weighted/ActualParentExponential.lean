import ActualParentExact
import ActualParentRate
import ParentWaveExhaustionRate

/-!
# Exponential convergence of the canonical physical parent optima

The actual bounded elliptic foliation improves the logarithmic escape
estimate. Finite-mark transport then gives a geometric error in the
literal physical period, for the complete canonical suprema.
-/

namespace ActualParentExponential

open Set Filter Metric MarkedSlitTransport SlitWaveLimit
open ActualParentSupremum ActualParentMarks ActualParentRate ActualParentExact
open NearTwoTip NearTwoShooting LoopsLimitingCrestParameter
open scoped Topology ENNReal
noncomputable section

theorem physical_comparison_of_radius {p : ℕ} (hp : 30 ≤ p) {c k R C : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0)
    (hfit : R+markError c p k < targetRadius c p)
    (hcut : width (limitMarking k hk) univ ≤
      width (limitMarking k hk) (closedBall (0:ℂ) R)+ENNReal.ofReal (C/Real.sqrt R)) :
    physicalParentWidth (by omega : 17 ≤ p) hc hk hroot ≤
        periodDistortion c p k * limitingParentWidth k hk ∧
      limitingParentWidth k hk ≤
        periodDistortion c p k * physicalParentWidth (by omega : 17 ≤ p) hc hk hroot +
          ENNReal.ofReal (C/Real.sqrt R) := by
  have hs : markError c p k < 1/100 := (markError_small hp hc hk hroot).trans (by norm_num)
  have hs' : cutError (markCoords (limitMarking k hk))
      (markCoords (actualMarking (by omega : 17 ≤ p) hc hk hroot)) < (1/100:ℝ) := by
    simpa only [markCoords_limitMarking,markCoords_actualMarking,markError] using hs
  have hfit' : R+cutError (markCoords (limitMarking k hk))
      (markCoords (actualMarking (by omega : 17 ≤ p) hc hk hroot)) < targetRadius c p := by
    simpa only [markCoords_limitMarking,markCoords_actualMarking,markError] using hfit
  have hu := width_small_marks_upper (limitMarking k hk)
    (actualMarking (by omega : 17 ≤ p) hc hk hroot) (by norm_num : (0:ℝ)<1/100)
    (limitMarking_separated hk) hs' (ball (0:ℂ) (targetRadius c p))
  have hl := width_small_marks_lower (limitMarking k hk)
    (actualMarking (by omega : 17 ≤ p) hc hk hroot) (by norm_num : (0:ℝ)<1/100)
    (limitMarking_separated hk) hs' hfit'
  have hl' := hcut.trans (add_le_add hl le_rfl)
  rw [physicalParentWidth_eq_actual]
  constructor
  · simpa only [actualParentWidth,limitingParentWidth,periodDistortion,markError,
      markCoords_limitMarking,markCoords_actualMarking] using hu
  · simpa only [actualParentWidth,limitingParentWidth,periodDistortion,markError,
      markCoords_limitMarking,markCoords_actualMarking] using hl'

private theorem abs_sub_le_of_bounds {P Q D e : ℝ}
    (hD : 1 ≤ D) (he : 0 ≤ e) (hu : P ≤ D*Q) (hl : Q ≤ D*P+e) :
    |P-Q| ≤ (D-1)*Q+e := by
  by_cases hpq : P ≤ Q
  · rw [abs_of_nonpos (sub_nonpos.mpr hpq)]
    have hm := mul_le_mul_of_nonneg_left hpq (sub_nonneg.mpr hD)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hpq))]
    linarith

theorem physical_error_of_radius {p : ℕ} (hp : 30 ≤ p) {c k R C : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0)
    (hC : 0 ≤ C) (_hR : 0 < R) (hfit : R+markError c p k < targetRadius c p)
    (hcut : width (limitMarking k hk) univ ≤
      width (limitMarking k hk) (closedBall (0:ℂ) R)+ENNReal.ofReal (C/Real.sqrt R)) :
    |(physicalParentWidth (by omega : 17 ≤ p) hc hk hroot).toReal-limitCoefficient k| ≤
      1600*(4*3906*23646*scale p)*limitCoefficient k+C/Real.sqrt R := by
  have hcomp := physical_comparison_of_radius hp hc hk hroot hfit hcut
  have hPn := physicalParentWidth_ne_top (by omega : 17 ≤ p) hc hk hroot
  have hQn := limitingParentWidth_ne_top k hk
  have hDn : periodDistortion c p k ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : 0 ≤ C/Real.sqrt R := div_nonneg hC (Real.sqrt_nonneg R)
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top hDn hQn) hcomp.1
  have hl := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hDn hPn,ENNReal.ofReal_ne_top⟩) hcomp.2
  rw [ENNReal.toReal_mul,limitingParentWidth_toReal] at hu
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hDn hPn) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal he,limitingParentWidth_toReal] at hl
  have hD := distortion_real_bounds (markError_nonneg c p k) (markError_small hp hc hk hroot).le
  have habs := abs_sub_le_of_bounds hD.1 he hu hl
  have hE := markError_le (by omega : 17 ≤ p) hc hk hroot
  have hcoeff : (periodDistortion c p k).toReal-1 ≤ 1600*(4*3906*23646*scale p) := by
    dsimp only [periodDistortion]
    linarith [hD.2]
  exact habs.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff (limitCoefficient_pos hk).le) le_rfl)

theorem exponential_radius_fits {p : ℕ} (hp : 30 ≤ p) {c k : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    (2:ℝ)^p/32+markError c p k < targetRadius c p := by
  have hpow : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  have hr := targetRadius_lower hc
  have he := markError_small hp hc hk hroot
  linarith

private theorem sqrt_two_pow (p : ℕ) : Real.sqrt ((2:ℝ)^p) = (Real.sqrt 2)^p := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]

theorem inverse_sqrt_radius (p : ℕ) :
    1/Real.sqrt ((2:ℝ)^p/32) = Real.sqrt 32*((Real.sqrt 2)⁻¹)^p := by
  rw [Real.sqrt_div (by positivity),sqrt_two_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow,one_mul]

theorem exponential_ratio_bounds : 0 < (Real.sqrt (2:ℝ))⁻¹ ∧ (Real.sqrt (2:ℝ))⁻¹ < 1 := by
  have hs : 0 < Real.sqrt (2:ℝ) := by positivity
  refine ⟨inv_pos.mpr hs,?_⟩
  apply (inv_lt_one₀ hs).mpr
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Uniform geometric convergence for the complete physical optima.
The constant is independent of the period and of the actual parameter. -/
theorem physical_parent_exponential_error {k : ℝ}
    (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ (N : ℕ) (_hN : 30 ≤ N),
      ∀ (p : ℕ) (hp : N ≤ p) (c : ℝ) (hc : ActualTip p c),
        |(physicalParentWidth (by omega : 17 ≤ p) hc hk hroot).toReal-limitCoefficient k| ≤
          C*((Real.sqrt (2:ℝ))⁻¹)^p := by
  obtain ⟨C₀,hC₀,R₀,hR₀,hcut⟩ :=
    ParentWaveExhaustionRate.canonical_parent_closedDisk_inverse_sqrt_exhaustion (limitMarking k hk)
  have ht : Tendsto (fun p : ℕ => (2:ℝ)^p/32) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_div_const (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop R₀)
  let A : ℝ := 1600*(4*3906*23646)*limitCoefficient k
  let B : ℝ := C₀*Real.sqrt 32
  have hA : 0 < A := by dsimp [A]; positivity [limitCoefficient_pos hk]
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A+B,add_pos hA hB,max 30 N,le_max_left _ _,?_⟩
  intro p hp c hc
  have hp30 : 30 ≤ p := (le_max_left _ _).trans hp
  have hRN : R₀ < (2:ℝ)^p/32 := hN p ((le_max_right _ _).trans hp)
  have hb := physical_error_of_radius hp30 hc hk hroot hC₀.le (hR₀.trans hRN)
    (exponential_radius_fits hp30 hc hk hroot) (hcut _ hRN)
  have hAe : 1600*(4*3906*23646*scale p)*limitCoefficient k = A*(1/4:ℝ)^p := by
    dsimp [A,scale]
    ring
  have hBe : C₀/Real.sqrt ((2:ℝ)^p/32) = B*((Real.sqrt (2:ℝ))⁻¹)^p := by
    calc
      _ = C₀*(1/Real.sqrt ((2:ℝ)^p/32)) := by ring
      _ = C₀*(Real.sqrt 32*((Real.sqrt (2:ℝ))⁻¹)^p) := by rw [inverse_sqrt_radius]
      _ = _ := by dsimp [B]; ring
  rw [hAe,hBe] at hb
  have hs : 0 < Real.sqrt (2:ℝ) := by positivity
  have hs4 : Real.sqrt (2:ℝ) ≤ 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hq : (1/4:ℝ) ≤ (Real.sqrt (2:ℝ))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hs hs4
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hq p
  exact hb.trans (by
    have hm := mul_le_mul_of_nonneg_left hpow hA.le
    nlinarith only [hm])

/-- The same quantitative theorem for the uniquely identified source
signed-chart sequence, using the proved canonical parameter selection. -/
theorem canonical_parent_exponential_error {k : ℝ}
    (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ (N : ℕ) (_hN : 30 ≤ N),
      ∀ (p : ℕ) (hp : N ≤ p),
        |(physicalParentWidth (by omega : 17 ≤ p)
          (ActualParentSelection.canonicalParameter_actual p (by omega)) hk hroot).toReal-
            limitCoefficient k| ≤ C*((Real.sqrt (2:ℝ))⁻¹)^p := by
  obtain ⟨C,hC,N,hN,hbound⟩ := physical_parent_exponential_error hk hroot
  exact ⟨C,hC,N,hN,fun p hp => hbound p hp _
    (ActualParentSelection.canonicalParameter_actual p (by omega))⟩

end
end ActualParentExponential


