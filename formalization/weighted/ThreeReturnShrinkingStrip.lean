import CollarHorizontalFamily

/-!
A strip running close to the outer circle forces a large standard
two-modulus. The estimate uses genuine last-contact joining segments.
-/

namespace ThreeReturnShrinkingStrip

open Set Metric MeasureTheory Filter
open CollarExtremalLength CollarCapacityLower CollarStraightLength
open CollarHorizontalFamily CollarMetricEnergy
open scoped ENNReal NNReal Topology

noncomputable section

private theorem strip_joining {K : Set ℂ} {R y x : ℝ}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 R)
    (hR : 0 < R) (hx : 0 ≤ x) (hpoint : horizontal y x ∈ K) :
    ∃ a b : ℝ, x ≤ a ∧ a < b ∧ b ≤ R ∧
      Joining K R (straightCurve y a b) := by
  have hn : ‖horizontal y x‖ < R := by simpa using hinside hpoint
  have hy : |y| < R := by
    have hi := Complex.abs_im_le_norm (horizontal y x)
    have he : (horizontal y x).im = y := by simp [horizontal]
    rw [he] at hi
    exact hi.trans_lt hn
  obtain ⟨b, hbpos, hbR, hbnorm, hbinner⟩ := horizontal_circle_exit hR hy
  have hxb : x < b := by
    by_contra! hnxb
    have hsq := mul_self_le_mul_self hbpos.le hnxb
    have hnorm := mul_self_lt_mul_self (norm_nonneg (horizontal y x)) hn
    have hs := horizontal_norm_sq y x
    have ht := horizontal_norm_sq y b
    rw [hbnorm] at ht
    nlinarith only [hsq, hnorm, hs, ht]
  let S : Set ℝ := Icc x b ∩ horizontal y ⁻¹' K
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (hK.isClosed.preimage (horizontal_lipschitz y).continuous)
  have hSx : x ∈ S := ⟨⟨le_rfl, hxb.le⟩, hpoint⟩
  obtain ⟨a, ha⟩ := hS.exists_isGreatest ⟨x, hSx⟩
  have hxa : x ≤ a := ha.1.1.1
  have haK : horizontal y a ∈ K := ha.1.2
  have hab : a < b := by
    have hn' : ‖horizontal y a‖ < R := by simpa using hinside haK
    by_contra h
    have he : a = b := le_antisymm ha.1.1.2 (le_of_not_gt h)
    rw [he, hbnorm] at hn'
    exact lt_irrefl _ hn'
  refine ⟨a, b, hxa, hab, hbR, ?_, ?_, ?_⟩
  · change horizontal y (a+(b-a)*0) ∈ K
    simpa using haK
  · change horizontal y (a+(b-a)*1) ∈ sphere 0 R
    simpa only [mul_one, add_sub_cancel, mem_sphere_zero_iff_norm] using hbnorm
  · intro t ht
    have hat : a < a+(b-a)*t := by
      nlinarith [mul_pos (sub_pos.mpr hab) ht.1]
    have htb : a+(b-a)*t < b := by
      nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht.2)]
    change horizontal y (a+(b-a)*t) ∈ ball 0 R \ K
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball_zero_iff] using hbinner _ (hx.trans (hxa.trans hat.le)) htb
    · intro hmem
      have hs : a+(b-a)*t ∈ S := ⟨⟨hxa.trans hat.le, htb.le⟩, hmem⟩
      exact (not_le_of_gt hat) (ha.2 hs)

private theorem slice_energy {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) {x R : ℝ} (hxR : x < R) (y : ℝ)
    (hlength : 1 ≤ ∫⁻ u in Icc x R, ρ (horizontal y u)) :
    ENNReal.ofReal (1/(R-x)) ≤ ∫⁻ u in Icc x R, (ρ (horizontal y u))^(2 : ℕ) := by
  have hmass : (volume.restrict (Icc x R)) univ = ENNReal.ofReal (R-x) := by
    simp
  have hd := sub_pos.mpr hxR
  have h := reciprocal_mass_le_square_integral
    (μ := volume.restrict (Icc x R))
    ((hρ.comp (horizontal_lipschitz y).continuous.measurable).aemeasurable)
    (by rw [hmass]; exact (ENNReal.ofReal_pos.mpr hd).ne')
    (by rw [hmass]; exact ENNReal.ofReal_ne_top) hlength
  rw [one_div, ENNReal.ofReal_inv_of_pos hd]
  simpa only [hmass, Function.comp_apply] using h

/-- The complete physical joining family has two-modulus at least the
height of a vertical section of its compact plate divided by its
horizontal clearance from the outer disk. No boundary regularity is needed. -/
theorem strip_curveModulus_lower {K : Set ℂ} {x R h : ℝ}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 R)
    (hx : 0 ≤ x) (hxR : x < R) (hh : 0 < h)
    (hstrip : ∀ y ∈ Icc (-h) h, horizontal y x ∈ K) :
    ENNReal.ofReal (2*h/(R-x)) ≤ curveModulus K R := by
  apply le_sInf
  rintro _ ⟨ρ, hρ, rfl⟩
  have hm : Measurable ρ := hρ.1
  let J : Set ℝ := Ioc (-h) h
  have hslice : ∀ᵐ y ∂volume.restrict J,
      ENNReal.ofReal (1/(R-x)) ≤ ∫⁻ u in Icc x R, (ρ (horizontal y u))^(2 : ℕ) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet J)] with y hy
    obtain ⟨a, b, ha, hab, hb, hj⟩ := strip_joining hK hinside
      (hx.trans_lt hxR) hx (hstrip y ⟨hy.1.le, hy.2⟩)
    have hl := hρ.2 (straightCurve y a b) hj
    rw [metricLength_straightCurve hab hm] at hl
    exact slice_energy hm hxR y (hl.trans (lintegral_mono_set (Icc_subset_Icc ha hb)))
  have hconst : (∫⁻ _y in J, ENNReal.ofReal (1/(R-x))) =
      ENNReal.ofReal (2*h/(R-x)) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    change ENNReal.ofReal (1/(R-x)) * volume (Ioc (-h) h) = _
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1/(R-x))]
    congr 1
    ring
  have hmeas : Measurable (fun z : ℂ => (ρ z)^(2 : ℕ)) := hm.pow_const 2
  change ENNReal.ofReal (2*h/(R-x)) ≤ ∫⁻ z : ℂ, (ρ z)^(2 : ℕ)
  calc
    ENNReal.ofReal (2*h/(R-x)) = ∫⁻ _y in J, ENNReal.ofReal (1/(R-x)) := hconst.symm
    _ ≤ ∫⁻ y in J, ∫⁻ u in Icc x R, (ρ (horizontal y u))^(2 : ℕ) := lintegral_mono_ae hslice
    _ ≤ ∫⁻ y in J, ∫⁻ u : ℝ, (ρ (horizontal y u))^(2 : ℕ) :=
      lintegral_mono (fun _ => setLIntegral_le_lintegral _ _)
    _ ≤ ∫⁻ y : ℝ, ∫⁻ u : ℝ, (ρ (horizontal y u))^(2 : ℕ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ q : ℝ × ℝ, (ρ (horizontal q.1 q.2))^(2 : ℕ)
        ∂((volume : Measure ℝ).prod volume) :=
      (lintegral_prod _ (hmeas.comp horizontal_measurePreserving.measurable).aemeasurable).symm
    _ = ∫⁻ z : ℂ, (ρ z)^(2 : ℕ) := horizontal_measurePreserving.lintegral_comp hmeas

theorem strip_extremalLength_upper {K : Set ℂ} {x R h : ℝ}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 R)
    (hx : 0 ≤ x) (hxR : x < R) (hh : 0 < h)
    (hstrip : ∀ y ∈ Icc (-h) h, horizontal y x ∈ K) :
    extremalLength K R ≤ ENNReal.ofReal ((R-x)/(2*h)) := by
  change (curveModulus K R)⁻¹ ≤ _
  calc
    (curveModulus K R)⁻¹ ≤ (ENNReal.ofReal (2*h/(R-x)))⁻¹ :=
      ENNReal.inv_le_inv.mpr (strip_curveModulus_lower hK hinside hx hxR hh hstrip)
    _ = ENNReal.ofReal ((2*h/(R-x))⁻¹) :=
      (ENNReal.ofReal_inv_of_pos (div_pos (by positivity) (sub_pos.mpr hxR))).symm
    _ = ENNReal.ofReal ((R-x)/(2*h)) := by rw [inv_div]

end
end ThreeReturnShrinkingStrip
