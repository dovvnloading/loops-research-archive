import ParentWaveRectangleTransport

/-!
# Bounded canonical reflected foliations

A uniform bound on the literal inverse image of a rectangle strip places
its complete reflected foliation inside the physical disk. Its exact
trace modulus remains half the rectangle ratio.
-/

namespace ParentWaveBoundedFoliation

open Set Function MeasureTheory MarkedSlitTransport SlitWaveModulus
open ParentWaveReflection ParentWaveRectangleModulus ParentWaveRectangleFoliation
open ParentWaveRectangleTransport
open scoped ENNReal NNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Reflection preserves a disk bound on the original full upper traces. -/
theorem reflectedFamily_parentWave_ball {M : Marking} {Γ : Set Curve}
    (hΓ : UpperWave M Γ) {r : ℝ}
    (hbound : ∀ γ ∈ Γ, ∀ z ∈ trace γ, ‖z‖ < r) :
    ParentWave M (Metric.ball 0 r) (reflectedFamily hΓ) := by
  have hp := reflectedFamily_parentWave hΓ
  refine ⟨hp.borel, ?_, hp.disjoint⟩
  rintro η ⟨γ,hγ,rfl⟩
  refine { reflectedCurve_parentLeaf (hΓ.leaf γ hγ) with inside := ?_ }
  intro t ht
  have hz : reflectedCurve γ (hΓ.leaf γ hγ) t ∈
      trace (reflectedCurve γ (hΓ.leaf γ hγ)) := ⟨t,rfl⟩
  rw [reflectedCurve_trace] at hz
  rcases hz with ⟨z,hz,he⟩ | hz
  · rw [← he]
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_conj] using hbound γ hγ z hz
  · simpa only [Metric.mem_ball,dist_zero_right] using
      hbound γ hγ (reflectedCurve γ (hΓ.leaf γ hγ) t) hz

/-- The complete transported and reflected foliation realizes the exact
rectangle ratio inside the specified physical disk. -/
theorem exists_parentWave_of_chart_ball (C : ParentWaveConformal.Chart)
    {M : Marking} {R a b r : ℝ} {F : ℂ → ℂ}
    (hF : ContinuousOn F (rectangle R a b)) (hR : 0 < R)
    (hFinj : InjOn F (rectangle R a b))
    (hsource : rectangleInterior R a b ⊆ C.homeomorph.source)
    (hFC : EqOn F C.homeomorph (rectangleInterior R a b))
    (hfirst : ∀ y ∈ Ioo a b,M.ends (F (CollarCapacityLower.horizontal y 0)))
    (hlast : ∀ y ∈ Ioo a b,
      (F (CollarCapacityLower.horizontal y R)).im = 0 ∧
      (F (CollarCapacityLower.horizontal y R)).re < M.left)
    (hupper : ∀ z : ℂ,z.re ∈ Ioo 0 R → z.im ∈ Ioo a b → 0 < (F z).im)
    (hbound : ∀ z ∈ rectangle R a b, ‖F z‖ < r) :
    ∃ Γ : Set Curve,ParentWave M (Metric.ball 0 r) Γ ∧
      modulus (traces Γ) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((b-a)/R) := by
  have hu := chartFamily_upperWave hF hR hFinj hfirst hlast hupper
  refine ⟨reflectedFamily hu,reflectedFamily_parentWave_ball hu ?_,?_⟩
  · rintro γ ⟨y,rfl⟩ z ⟨t,rfl⟩
    exact hbound (rectangleCurve R y t) (rectangleCurve_mem hR y.2 t)
  · rw [ParentWaveReflectionModulus.reflected_modulus_eq_half_upper,
      chartFamily_modulus C hF hR hsource hFC]

/-- A bound on the actual inverse chart gives a quantitative lower bound
for the canonical disk supremum over all Borel parent waves. -/
theorem parent_width_lower_of_chart_ball (C : ParentWaveConformal.Chart)
    {M : Marking} {R a b r : ℝ} {F : ℂ → ℂ}
    (hF : ContinuousOn F (rectangle R a b)) (hR : 0 < R)
    (hFinj : InjOn F (rectangle R a b))
    (hsource : rectangleInterior R a b ⊆ C.homeomorph.source)
    (hFC : EqOn F C.homeomorph (rectangleInterior R a b))
    (hfirst : ∀ y ∈ Ioo a b,M.ends (F (CollarCapacityLower.horizontal y 0)))
    (hlast : ∀ y ∈ Ioo a b,
      (F (CollarCapacityLower.horizontal y R)).im = 0 ∧
      (F (CollarCapacityLower.horizontal y R)).re < M.left)
    (hupper : ∀ z : ℂ,z.re ∈ Ioo 0 R → z.im ∈ Ioo a b → 0 < (F z).im)
    (hbound : ∀ z ∈ rectangle R a b, ‖F z‖ < r) :
    (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((b-a)/R) ≤
      SlitWaveLimit.width M (Metric.ball 0 r) := by
  obtain ⟨Γ,hΓ,hmod⟩ := exists_parentWave_of_chart_ball C hF hR hFinj hsource hFC
    hfirst hlast hupper hbound
  rw [← hmod]
  exact SlitWaveLimit.modulus_le_width hΓ

end
end ParentWaveBoundedFoliation
