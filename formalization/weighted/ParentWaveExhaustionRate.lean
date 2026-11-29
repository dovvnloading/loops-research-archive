import ParentWaveEllipticTail
import ParentWaveBoundedFoliation
import ParentWaveExact

/-!
# Inverse-square-root exhaustion of the canonical parent width

Trimming only the rows near the actual infinite corner leaves a complete
physical parent foliation inside the large disk. Its exact canonical
modulus gives a quantitative exhaustion bound for the original supremum.
-/

namespace ParentWaveExhaustionRate

open Set Complex Metric
open MarkedSlitTransport SlitWaveModulus
open ParentWaveElliptic ParentWavePhysicalChart ParentWavePhysicalInverse
open ParentWaveRectangle ParentWaveRectangleModulus ParentWaveRectangleTransport
open ParentWaveEllipticTail ParentWaveBoundedFoliation
open scoped ENNReal Topology

noncomputable section

/-- A full family of actual parent leaves survives after deleting the
rows within the explicit tail budget of the infinite corner. -/
theorem exists_parentWave_of_tail (M : Marking)
    {E : ℂ → ℂ} {L : ℂ} {K R₀ R : ℝ}
    (hE : ∀ t ∈ quadrant, HasDerivAt E
      (differential (M.first-M.left) (M.second-M.left) t) t)
    (hc : ContinuousOn E (closure quadrant))
    (hinfty : UniformLimitAtInfinity E (closure quadrant) L)
    (hK : 0 < K) (hR₀ : 0 < R₀) (hR : R₀ < R)
    (htail : ∀ z ∈ closedUpperHalfPlane, R₀ < ‖z‖ →
      dist (forward M.left (M.first-M.left) E z) (L-offset (M.first-M.left) E) ≤
        K/Real.sqrt ‖z‖) :
    ∃ Γ : Set Curve, ParentWave M (ball (0:ℂ) R) Γ ∧
      modulus (traces Γ) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        ((height (M.first-M.left) (M.second-M.left) E-K/Real.sqrt R) /
          ParentWavePhysicalChart.width (M.first-M.left) E) := by
  have hB := sub_pos.mpr M.left_lt_first
  have hBC := sub_lt_sub_right M.first_lt_second M.left
  have hI := (dimensions_pos (M.first-M.left) (M.second-M.left) hB hBC hE hc).1
  have hδ : 0 < K/Real.sqrt R := div_pos hK (Real.sqrt_pos.mpr (hR₀.trans hR))
  let I := ParentWavePhysicalChart.width (M.first-M.left) E
  let J := height (M.first-M.left) (M.second-M.left) E
  let F := physicalInverse M.left (M.first-M.left) E
  let C := ParentWaveConformal.inverse (conformalChart M.left M.first M.second E hE)
  have hrows : Ioo (-J+K/Real.sqrt R) 0 ⊆ Ioo (-J) 0 := by
    intro y hy
    exact ⟨by linarith [hy.1],hy.2⟩
  have hstrip : rectangle I (-J+K/Real.sqrt R) 0 ⊆
      strip (M.first-M.left) (M.second-M.left) E :=
    fun z hz => ⟨hz.1,hrows hz.2⟩
  have hopen : rectangleInterior I (-J+K/Real.sqrt R) 0 ⊆ openRectangle I J :=
    fun z hz => ⟨hz.1,hrows hz.2⟩
  have hF : ContinuousOn F (rectangle I (-J+K/Real.sqrt R) 0) :=
    (physicalInverse_continuous M.left (M.first-M.left) (M.second-M.left)
      hB hBC hE hc hinfty).mono hstrip
  have hFinj : InjOn F (rectangle I (-J+K/Real.sqrt R) 0) :=
    (physicalInverse_injective M.left (M.first-M.left) (M.second-M.left)
      hB hBC hE hc hinfty).mono hstrip
  have hsource : rectangleInterior I (-J+K/Real.sqrt R) 0 ⊆ C.homeomorph.source := by
    rw [show C.homeomorph.source = rectangleInterior I (-J) 0 from
      inverse_chart_source M.left M.first M.second M.left_lt_first M.first_lt_second hE hc hinfty]
    exact hopen
  have hFC : EqOn F C.homeomorph (rectangleInterior I (-J+K/Real.sqrt R) 0) :=
    (physicalInverse_eq_chart_inverse M.left M.first M.second M.left_lt_first
      M.first_lt_second hE hc hinfty).mono hopen
  have hfirst := fun y hy => physicalInverse_ending_atom M hE hc hinfty (y := y) (hrows hy)
  have hlast := fun y hy => physicalInverse_left_ray M hE hc hinfty (y := y) (hrows hy)
  have hupper : ∀ z : ℂ, z.re ∈ Ioo 0 I →
      z.im ∈ Ioo (-J+K/Real.sqrt R) 0 → 0 < (F z).im := by
    intro z hzr hzi
    exact physicalInverse_upper M.left M.first M.second M.left_lt_first M.first_lt_second
      hE hc hinfty ⟨hzr,hrows hzi⟩
  have hbound : ∀ z ∈ rectangle I (-J+K/Real.sqrt R) 0, ‖F z‖ < R := by
    intro z hz
    have h := physicalInverse_mem_ball_of_row M.left M.first M.second M.left_lt_first
      M.first_lt_second hE hc hinfty hK hR₀ hR htail hz
    simpa only [mem_ball,dist_zero_right] using h
  obtain ⟨Γ,hΓ,hmod⟩ := exists_parentWave_of_chart_ball C hF hI hFinj
    hsource hFC hfirst hlast hupper hbound
  refine ⟨Γ,hΓ,?_⟩
  have he : 0-(-J+K/Real.sqrt R) = J-K/Real.sqrt R := by ring
  simpa only [he] using hmod

/-- The actual canonical disk supremum approaches the actual full-plane
supremum with inverse-square-root error in the physical disk radius. -/
theorem canonical_parent_inverse_sqrt_exhaustion (M : Marking) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ < R →
        (SlitWaveLimit.width M univ).toReal-C/Real.sqrt R ≤
          (SlitWaveLimit.width M (ball (0:ℂ) R)).toReal ∧
        (SlitWaveLimit.width M (ball (0:ℂ) R)).toReal ≤
          (SlitWaveLimit.width M univ).toReal := by
  have hB := sub_pos.mpr M.left_lt_first
  have hBC := sub_lt_sub_right M.first_lt_second M.left
  obtain ⟨E,_,hE,hc,_⟩ := ParentWaveCanonicalFoliation.exists_elliptic_extension
    (M.first-M.left) (M.second-M.left) hB hBC
  obtain ⟨L,K,hK,r,hr,hinfty,htail⟩ :=
    physical_forward_tail M.left (M.first-M.left) (M.second-M.left) hE hc
  let I := ParentWavePhysicalChart.width (M.first-M.left) E
  let J := height (M.first-M.left) (M.second-M.left) E
  have hdim := dimensions_pos (M.first-M.left) (M.second-M.left) hB hBC hE hc
  have hI : 0 < I := hdim.1
  have hJ : 0 < J := hdim.2
  refine ⟨K/(2*I),by positivity,r+(K/J)^2+1,by positivity,?_⟩
  intro R hR
  have hRr : r < R := by nlinarith only [hR,sq_nonneg (K/J)]
  have hRp : 0 < R := hr.trans hRr
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRp
  have hroot : K/J < Real.sqrt R := by
    have hs := Real.sq_sqrt hRp.le
    have hKJ : 0 < K/J := div_pos hK hJ
    nlinarith only [hR,hr,hs,Real.sqrt_nonneg R,hKJ]
  have hδJ : K/Real.sqrt R < J := by
    apply (div_lt_iff₀ hsR).mpr
    have h := (div_lt_iff₀ hJ).mp hroot
    nlinarith only [h]
  obtain ⟨Γ,hΓ,hmod⟩ := exists_parentWave_of_tail M hE hc hinfty hK hr hRr htail
  have hlower := SlitWaveLimit.modulus_le_width hΓ
  rw [hmod] at hlower
  have hupper := SlitWaveLimit.width_mono M (subset_univ (ball (0:ℂ) R))
  have hplanetop : SlitWaveLimit.width M univ ≠ ⊤ := by
    rw [ParentWaveExact.parent_width_eq_coefficient]
    exact ENNReal.ofReal_ne_top
  have hdisktop : SlitWaveLimit.width M (ball (0:ℂ) R) ≠ ⊤ :=
    ne_top_of_le_ne_top hplanetop hupper
  have hreal := ENNReal.toReal_mono hdisktop hlower
  have hratio : 0 ≤ (J-K/Real.sqrt R)/I := div_nonneg (sub_pos.mpr hδJ).le hI.le
  have hleft : ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((J-K/Real.sqrt R)/I)).toReal =
      (J-K/Real.sqrt R)/(2*I) := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hratio]
    norm_num
    ring
  change ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((J-K/Real.sqrt R)/I)).toReal ≤ _ at hreal
  rw [hleft] at hreal
  have hplane : (SlitWaveLimit.width M univ).toReal = J/(2*I) := by
    rw [ParentWaveExact.parent_width_eq_coefficient,
      ← ParentWaveExact.period_ratio_eq_coefficient M hE hc,
      ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (div_pos hJ hI).le]
    norm_num
    ring
  refine ⟨?_,ENNReal.toReal_mono hplanetop hupper⟩
  rw [hplane]
  have he : J/(2*I)-(K/(2*I))/Real.sqrt R = (J-K/Real.sqrt R)/(2*I) := by ring
  rw [he]
  exact hreal

/-- Additive form of the same canonical estimate, with no conversion of
the width to a real number in its statement. -/
theorem canonical_parent_inverse_sqrt_exhaustion_ennreal (M : Marking) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ < R →
        SlitWaveLimit.width M univ ≤
          SlitWaveLimit.width M (ball (0:ℂ) R) + ENNReal.ofReal (C/Real.sqrt R) := by
  obtain ⟨C,hC,R₀,hR₀,h⟩ := canonical_parent_inverse_sqrt_exhaustion M
  refine ⟨C,hC,R₀,hR₀,?_⟩
  intro R hR
  have hbound := (h R hR).1
  have hplanetop : SlitWaveLimit.width M univ ≠ ⊤ := by
    rw [ParentWaveExact.parent_width_eq_coefficient]
    exact ENNReal.ofReal_ne_top
  have hdisktop : SlitWaveLimit.width M (ball (0:ℂ) R) ≠ ⊤ :=
    ne_top_of_le_ne_top hplanetop
      (SlitWaveLimit.width_mono M (subset_univ (ball (0:ℂ) R)))
  calc
    SlitWaveLimit.width M univ =
        ENNReal.ofReal (SlitWaveLimit.width M univ).toReal :=
      (ENNReal.ofReal_toReal hplanetop).symm
    _ ≤ ENNReal.ofReal ((SlitWaveLimit.width M (ball (0:ℂ) R)).toReal +
        C/Real.sqrt R) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = SlitWaveLimit.width M (ball (0:ℂ) R) + ENNReal.ofReal (C/Real.sqrt R) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
        (div_nonneg hC.le (Real.sqrt_nonneg R)), ENNReal.ofReal_toReal hdisktop]

/-- The identical bound for closed disks, used when transporting the
limiting marks to the actual finite-period parameter. -/
theorem canonical_parent_closedDisk_inverse_sqrt_exhaustion (M : Marking) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, R₀ < R →
        SlitWaveLimit.width M univ ≤
          SlitWaveLimit.width M (closedBall (0:ℂ) R) + ENNReal.ofReal (C/Real.sqrt R) := by
  obtain ⟨C,hC,R₀,hR₀,h⟩ := canonical_parent_inverse_sqrt_exhaustion_ennreal M
  refine ⟨C,hC,R₀,hR₀,?_⟩
  intro R hR
  exact (h R hR).trans (add_le_add
    (SlitWaveLimit.width_mono M ball_subset_closedBall) le_rfl)

end
end ParentWaveExhaustionRate

