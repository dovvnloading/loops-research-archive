import MultiplierTransversality
import UniformMultiplierChart
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# The multiplier does not stall in a ring whose width is a power of the period

`marginAt_power`: for every `δ > 0` there are `κ > 0` and `e` such that the multiplier `λ` of a cycle of
exact period `P` has nonzero derivative with respect to the parameter whenever
`1 < |λ| < 1 + κ / P ^ e` and `|λ - 1| ≥ δ`.  Nothing is assumed.

If the derivative is zero, then the cycle carries a quadratic differential `Q` with double poles along
the cycle that is invariant under pushing forward, and that loses at most `4 π log |λ|` of its mass in
one step.  The proof shows that the loss is at least a power of the period.

1. `weak_koebe`, `weak_koebe_sub`: distortion of univalent maps with an entire left inverse.
2. `ratio_near_const`, `Marks.chain`, `Marks.ratio_chain`: along a chain of inverse branches the ratio
   of the pulled back differential and `Q` is almost a constant in `[0, 1]`, where `Q` is not small.
3. `lower_off_zeros`, `lower_diff`: `Q` is bounded below away from few points.  The number of these
   points does not depend on the period.
4. `Marks.no_critical_value`: the critical value does not lie deep inside the domain of an inverse
   branch.  Otherwise the ratio would go from one to zero along a path around the critical value.
5. `Marks.mark_to_mark`, `Marks.far_marks`: at the right scale no other point of the cycle is close.
6. `loss_ge`: the largest scale on which all inverse branches exist could be doubled if the loss were
   too small.
-/

open Set Filter Topology Metric MeasureTheory QuadraticEscape
namespace Transversality

/-- A nonvanishing holomorphic function on a ball has a holomorphic logarithm. -/
theorem exists_log {f : ℂ → ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball p r))
    (h0 : ∀ z ∈ ball p r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball p r) ∧ ∀ z ∈ ball p r, Complex.exp (g z) = f z := by
  have hd : DifferentiableOn ℂ (deriv f) (ball p r) := hf.deriv isOpen_ball
  obtain ⟨g, hg⟩ := (hd.div hf h0).isExactOn_ball
  have hp := mem_ball_self (x := p) hr
  set k : ℂ → ℂ := fun z => Complex.exp (g z) / f z with hk
  have hkd : ∀ z ∈ ball p r, HasDerivAt k 0 z := by
    intro z hz
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := (hg z hz).cexp.div h1 (h0 z hz)
    refine h2.congr_deriv ?_
    have := h0 z hz
    simp only [Pi.div_apply]
    field_simp; ring
  have hc : ∀ z ∈ ball p r, k z = k p := by
    intro z hz
    refine (convex_ball p r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (hkd w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hz hp
    rw [fderivWithin_of_isOpen isOpen_ball hw]; ext; simp [(hkd w hw).hasFDerivAt.fderiv]
  have hkp : k p ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (h0 p hp)
  refine ⟨fun z => g z - Complex.log (k p), fun z hz =>
    ((hg z hz).sub_const _).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  rw [Complex.exp_sub, Complex.exp_log hkp, ← hc z hz, hk]
  have := h0 z hz
  have := Complex.exp_ne_zero (g z)
  field_simp

/-- A nonvanishing holomorphic function on a ball has a holomorphic square root. -/
theorem exists_sqrt {f : ℂ → ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball p r))
    (h0 : ∀ z ∈ ball p r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball p r) ∧ ∀ z ∈ ball p r, g z ^ 2 = f z := by
  obtain ⟨g, hg, hg1⟩ := exists_log hr hf h0
  refine ⟨fun z => Complex.exp (g z / 2), (hg.div_const 2).cexp, fun z hz => ?_⟩
  rw [← hg1 z hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- A nonvanishing holomorphic function bounded by `M` is not much smaller than at the center. -/
theorem lower_bound {f : ℂ → ℂ} {p : ℂ} {r M m : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball p r))
    (h0 : ∀ z ∈ ball p r, f z ≠ 0) (hM : ∀ z ∈ ball p r, ‖f z‖ ≤ M) (hm : 0 < m) (hm1 : m ≤ ‖f p‖)
    {κ : ℝ} (hκ : κ < 1) {z : ℂ} (hz : ‖z - p‖ ≤ κ * r) :
    ‖f p‖ * Real.exp (-(2 * κ / (1 - κ) * Real.log (2 * M / m))) ≤ ‖f z‖ := by
  obtain ⟨g, hg, hg1⟩ := exists_log hr hf h0
  have hp := mem_ball_self (x := p) hr
  have hκ0 : 0 ≤ κ := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (z - p)]
  have hzb : z ∈ ball p r := by rw [mem_ball_iff_norm]; nlinarith
  have hMm : m ≤ M := hm1.trans (hM p hp)
  have hlog : 0 < Real.log (2 * M / m) := Real.log_pos (by rw [lt_div_iff₀ hm]; linarith)
  have hre : ∀ w ∈ ball p r, (g w).re = Real.log ‖f w‖ := fun w hw => by
    rw [← hg1 w hw, Complex.norm_exp, Real.log_exp]
  have hmaps : ∀ x ∈ ball (0 : ℂ) r, p + x ∈ ball p r := fun x hx => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hx
  have key := Complex.borelCaratheodory_zero (f := fun x => g (p + x) - g p) (z := z - p) hlog
    ((hg.comp (by fun_prop) hmaps).sub_const _) (fun x hx => by
      show (g (p + x) - g p).re ≤ _
      rw [Complex.sub_re, hre _ (hmaps x hx), hre p hp]
      have h1 : 0 < ‖f (p + x)‖ := norm_pos_iff.2 (h0 _ (hmaps x hx))
      have h2 : 0 < ‖f p‖ := norm_pos_iff.2 (h0 p hp)
      rw [← Real.log_div h1.ne' h2.ne']
      refine Real.log_le_log (div_pos h1 h2) (div_le_div₀ (by linarith) ?_ hm hm1)
      linarith [hM _ (hmaps x hx)]) hr (by rw [mem_ball_zero_iff]; nlinarith) (by simp)
  simp only [add_sub_cancel] at key
  have h3 : 2 * Real.log (2 * M / m) * ‖z - p‖ / (r - ‖z - p‖) ≤ 2 * κ / (1 - κ) * Real.log (2 * M / m) := by
    have h4 : 0 < r - ‖z - p‖ := by nlinarith
    have h5 : ‖z - p‖ / (r - ‖z - p‖) ≤ κ / (1 - κ) := by
      rw [div_le_div_iff₀ h4 (by linarith)]; nlinarith
    calc _ = 2 * Real.log (2 * M / m) * (‖z - p‖ / (r - ‖z - p‖)) := by ring
      _ ≤ 2 * Real.log (2 * M / m) * (κ / (1 - κ)) := by gcongr
      _ = _ := by ring
  have h6 := (Complex.abs_re_le_norm _).trans (key.trans h3)
  rw [Complex.sub_re, hre z hzb, hre p hp] at h6
  have h7 := (abs_le.1 h6).1
  have h1 : 0 < ‖f z‖ := norm_pos_iff.2 (h0 z hzb)
  have h2 : 0 < ‖f p‖ := norm_pos_iff.2 (h0 p hp)
  calc _ = Real.exp (Real.log ‖f p‖ + -(2 * κ / (1 - κ) * Real.log (2 * M / m))) := by
        rw [Real.exp_add, Real.exp_log h2]
    _ ≤ Real.exp (Real.log ‖f z‖) := Real.exp_le_exp.2 (by linarith)
    _ = _ := Real.exp_log h1

/-- A weak form of the Koebe quarter theorem and of the growth theorem, for maps with an entire
left inverse. -/
theorem weak_koebe {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hG : Differentiable ℂ G)
    (hGF : ∀ z ∈ ball (0 : ℂ) 1, G (F z) = z) (h0 : F 0 = 0) (h1 : deriv F 0 = 1) :
    (∀ w : ℂ, ‖w‖ < 1 / 24 → ∃ z ∈ ball (0 : ℂ) 1, F z = w) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖F z‖ ≤ 50000 := by
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hFd : ∀ z ∈ ball (0 : ℂ) 1, HasStrictDerivAt F (deriv F z) z := fun z hz =>
    (hF.analyticOnNhd isOpen_ball z hz).hasStrictDerivAt
  have hdG : ∀ z ∈ ball (0 : ℂ) 1, deriv G (F z) * deriv F z = 1 := by
    intro z hz
    have h2 := (hG (F z)).hasDerivAt.comp z (hFd z hz).hasDerivAt
    have h3 : HasDerivAt (G ∘ F) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hGF w hw)
    exact h2.unique h3
  have hopen : IsOpen (F '' ball 0 1) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
    rw [← (hFd z hz).map_nhds_eq (right_ne_zero_of_mul_eq_one (hdG z hz))]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  -- the image does not contain a ball of radius more than one
  have hsch : ∀ r : ℝ, 0 < r → ball 0 r ⊆ F '' ball 0 1 → r ≤ 1 := by
    intro r hr hs
    have hG0 : G 0 = 0 := by have := hGF 0 hz0; rwa [h0] at this
    have hm : MapsTo G (ball 0 r) (closedBall (G 0) 1) := by
      intro w hw; obtain ⟨z, hz, rfl⟩ := hs hw; rw [hGF z hz, hG0]; exact ball_subset_closedBall hz
    have h2 := Complex.norm_deriv_le_div_of_mapsTo_ball hG.differentiableOn hm hr
    have h3 := hdG 0 hz0
    rw [h0, h1, mul_one] at h3
    rw [h3, norm_one, le_div_iff₀ hr] at h2; linarith
  obtain ⟨w₀, hw₀, hmin⟩ : ∃ w₀ ∈ (F '' ball 0 1)ᶜ, ∀ w ∈ (F '' ball 0 1)ᶜ, ‖w₀‖ ≤ ‖w‖ := by
    have hne : ((F '' ball 0 1)ᶜ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      have := hsch 2 two_pos (by rw [h]; exact subset_univ _); norm_num at this
    obtain ⟨w, hw, h⟩ := hopen.isClosed_compl.exists_infDist_eq_dist hne 0
    refine ⟨w, hw, fun v hv => ?_⟩
    have := infDist_le_dist_of_mem (x := (0 : ℂ)) hv
    rwa [h, dist_zero_left, dist_zero_left] at this
  have hw0 : w₀ ≠ 0 := by rintro rfl; exact hw₀ ⟨0, hz0, h0⟩
  have hd0 : 0 < ‖w₀‖ := norm_pos_iff.2 hw0
  have hsub : ∀ w, ‖w‖ < ‖w₀‖ → w ∈ F '' ball 0 1 := by
    intro w hw; by_contra h; exact absurd (hmin w h) (not_le.2 hw)
  have hd1 : ‖w₀‖ ≤ 1 := hsch _ hd0 fun w hw => hsub w (mem_ball_zero_iff.1 hw)
  -- the square root
  obtain ⟨g', hg', hg1'⟩ := exists_sqrt (f := fun z => 1 - F z / w₀) one_pos
    ((differentiableOn_const _).sub (hF.div_const _)) (fun z hz e => by
      apply hw₀; refine ⟨z, hz, ?_⟩; field_simp at e; linear_combination -e)
  obtain ⟨g, hg, hg1, hg0⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z ^ 2 = 1 - F z / w₀) ∧ g 0 = 1 := by
    have h2 := hg1' 0 hz0
    simp only [h0, zero_div, sub_zero] at h2
    have h2' : g' 0 = 1 ∨ g' 0 = -1 := by
      have : (g' 0 - 1) * (g' 0 + 1) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).imp (fun h => by linear_combination h) fun h => by linear_combination h
    rcases h2' with h | h
    · exact ⟨g', hg', hg1', h⟩
    · exact ⟨fun z => -g' z, hg'.neg, fun z hz => by rw [neg_sq]; exact hg1' z hz,
        by show -g' 0 = 1; rw [h, neg_neg]⟩
  -- on the largest ball in the image the root has positive real part
  have hpos : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ < ‖w₀‖ → 0 < (g z).re := by
    intro z hz hlt
    have hGm : ∀ w ∈ ball (0 : ℂ) ‖w₀‖, G w ∈ ball (0 : ℂ) 1 ∧ F (G w) = w := by
      intro w hw; obtain ⟨x, hx, rfl⟩ := hsub w (mem_ball_zero_iff.1 hw); rw [hGF x hx]; exact ⟨hx, rfl⟩
    have hc : ContinuousOn (fun w => (g (G w)).re) (ball 0 ‖w₀‖) :=
      Complex.continuous_re.comp_continuousOn
        (hg.continuousOn.comp hG.continuous.continuousOn fun w hw => (hGm w hw).1)
    by_contra hle
    push Not at hle
    have hG0 : G 0 = 0 := by have := hGF 0 hz0; rwa [h0] at this
    have hpre := (convex_ball (0 : ℂ) ‖w₀‖).isPreconnected.intermediate_value
      (a := F z) (b := 0) (mem_ball_zero_iff.2 hlt) (mem_ball_self hd0) hc
    obtain ⟨w, hw, h⟩ := hpre (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by show (g (G (F z))).re ≤ 0; rwa [hGF z hz], by show 0 ≤ (g (G 0)).re; rw [hG0, hg0]; simp⟩)
    have h2 := hg1 (G w) (hGm w hw).1
    rw [(hGm w hw).2] at h2
    have h3 : (g (G w) ^ 2).re ≤ 0 := by
      have h' : (g (G w)).re = 0 := h
      rw [sq, Complex.mul_re, h']; nlinarith [sq_nonneg (g (G w)).im]
    rw [h2, Complex.sub_re, Complex.one_re] at h3
    have h4 := Complex.re_le_norm (w / w₀)
    rw [norm_div] at h4
    have h5 : ‖w‖ / ‖w₀‖ < 1 := (div_lt_one hd0).2 (mem_ball_zero_iff.1 hw)
    linarith
  have hom : ∀ z ∈ ball (0 : ℂ) 1, 2 / 5 ≤ ‖g z + 1‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have h2 := hg1 z hz
    have h3 : F z / w₀ = -((g z + 1) * (g z - 1)) := by linear_combination h2
    have h4 : ‖g z - 1‖ ≤ 12 / 5 := by
      calc ‖g z - 1‖ = ‖(g z + 1) - 2‖ := by ring_nf
        _ ≤ ‖g z + 1‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [Complex.norm_two]; linarith
    have h5 : ‖F z‖ / ‖w₀‖ < 1 := by
      rw [← norm_div, h3, norm_neg, norm_mul]; nlinarith [norm_nonneg (g z + 1), norm_nonneg (g z - 1)]
    have h6 := hpos z hz ((div_lt_one hd0).1 h5)
    have h7 := Complex.re_le_norm (g z + 1)
    rw [Complex.add_re, Complex.one_re] at h7; linarith
  set φ : ℂ → ℂ := fun z => (g z + 1)⁻¹ with hφ
  have hne : ∀ z ∈ ball (0 : ℂ) 1, g z + 1 ≠ 0 := fun z hz e => by
    have := hom z hz; rw [e, norm_zero] at this; norm_num at this
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := (hg.add_const 1).inv hne
  have hφb : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 5 / 2 := fun z hz => by
    rw [hφ, norm_inv]; exact (inv_anti₀ (by norm_num) (hom z hz)).trans (by norm_num)
  have hφ0 : φ 0 = 1 / 2 := by simp only [hφ, hg0]; norm_num
  have hgd : HasDerivAt g (-1 / (2 * w₀)) 0 := by
    have h2 := (hg.differentiableAt (isOpen_ball.mem_nhds hz0)).hasDerivAt
    have h3 : HasDerivAt (fun z => 1 - F z / w₀) (-(1 / w₀)) 0 := by
      have := ((hFd 0 hz0).hasDerivAt.div_const w₀).const_sub 1
      rwa [h1] at this
    have h4 : HasDerivAt (fun z => g z ^ 2) (-(1 / w₀)) 0 := h3.congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hz0] with w hw using hg1 w hw)
    have h5 := (h2.pow 2).unique h4
    simp only [hg0, Nat.cast_ofNat, Nat.add_one_sub_one, one_pow, mul_one] at h5
    have e : -1 / (2 * w₀) = deriv g 0 := by
      field_simp; field_simp at h5; linear_combination -h5
    rw [e]; exact h2
  have hd24 : 1 / 24 ≤ ‖w₀‖ := by
    have h2 : HasDerivAt φ (1 / (8 * w₀)) 0 := by
      have := (hgd.add_const (1 : ℂ)).inv (hne 0 hz0)
      refine this.congr_deriv ?_
      rw [hg0]; field_simp; norm_num
    have hm : MapsTo φ (ball 0 1) (closedBall (φ 0) 3) := fun z hz => by
      rw [mem_closedBall_iff_norm, hφ0]
      refine (norm_sub_le _ _).trans ?_
      have := hφb z hz; norm_num; linarith
    have h3 := Complex.norm_deriv_le_div_of_mapsTo_ball hφd hm one_pos
    rw [h2.deriv, norm_div, norm_one, norm_mul, div_one, div_le_iff₀ (by simp [hw0])] at h3
    norm_num at h3 ⊢; linarith
  refine ⟨fun w hw => ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, h⟩ := hsub w (hw.trans_le hd24); exact ⟨z, hz, h⟩
  have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have h2 := lower_bound one_pos hφd (fun z hz => inv_ne_zero (hne z hz)) hφb
    (m := 1 / 2) (by norm_num) (by rw [hφ0]; norm_num) (κ := 1 / 2) (by norm_num) (z := z)
    (by rw [sub_zero]; linarith)
  have h3 : Real.exp (-(2 * (1 / 2) / (1 - 1 / 2) * Real.log (2 * (5 / 2) / (1 / 2)))) = 1 / 100 := by
    rw [show -(2 * (1 / 2) / (1 - 1 / 2) * Real.log (2 * (5 / 2) / (1 / 2))) = -(Real.log 10 + Real.log 10) by
      norm_num; ring, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  rw [h3, hφ0, hφ, norm_inv] at h2
  have h4 : ‖g z + 1‖ ≤ 200 := by
    have h5 : 0 < ‖g z + 1‖ := norm_pos_iff.2 (hne z hzb)
    rw [le_inv_comm₀ (by norm_num) h5] at h2
    refine h2.trans (by norm_num)
  have h5 : ‖g z - 1‖ ≤ 202 := by
    calc ‖g z - 1‖ = ‖(g z + 1) - 2‖ := by ring_nf
      _ ≤ ‖g z + 1‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Complex.norm_two]; linarith
  have h6 : F z = -(w₀ * ((g z + 1) * (g z - 1))) := by
    have := hg1 z hzb; field_simp at this; linear_combination this
  rw [h6, norm_neg, norm_mul, norm_mul]
  calc ‖w₀‖ * (‖g z + 1‖ * ‖g z - 1‖) ≤ 1 * (200 * 202) := by gcongr
    _ ≤ 50000 := by norm_num

/-- So such a map is close to its linear part near the center. -/
theorem weak_koebe_sub {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hG : Differentiable ℂ G)
    (hGF : ∀ z ∈ ball (0 : ℂ) 1, G (F z) = z) (h0 : F 0 = 0) (h1 : deriv F 0 = 1) :
    ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖F z - z‖ ≤ 300000 * ‖z‖ ^ 2 := by
  intro z hz
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hb := (weak_koebe hF hG hGF h0 h1).2
  have h2 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun z => F z - z) (c := 0)
    (R₁ := 1 / 2) (R₂ := 60000) (n := 1) (z := z) ((hF.mono hsub).sub differentiableOn_id) (fun w hw => by
      rw [mem_closedBall_iff_norm, h0, sub_zero, sub_zero]
      have h3 := hb w (mem_ball_zero_iff.1 hw).le
      have h4 := mem_ball_zero_iff.1 hw
      refine (norm_sub_le _ _).trans ?_; linarith) (by
      have h3 := (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      rw [h1] at h3
      have h4 := (h3.sub (hasDerivAt_id (0 : ℂ))).isLittleO
      simp only [sub_self, smul_zero, sub_zero, pow_one] at h4 ⊢
      refine (h4.norm_right).congr_left fun w => ?_
      simp) (mem_ball_zero_iff.2 hz)
  rw [dist_eq_norm, h0, sub_zero, sub_zero, dist_zero_right] at h2
  refine h2.trans ?_
  have e : (60000 : ℝ) * (‖z‖ / (1 / 2)) ^ (1 + 1) = 240000 * ‖z‖ ^ 2 := by norm_num; ring
  rw [e]; nlinarith [sq_nonneg ‖z‖]

/-- The mean value property over a disc. -/
theorem integral_closedBall {θ : ℂ → ℂ} {y : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hθ : DifferentiableOn ℂ θ (ball y R)) :
    ∫ z in closedBall y r, θ z = (Real.pi * r ^ 2 : ℝ) * θ y := by
  have hsub : closedBall y r ⊆ ball y R := closedBall_subset_ball hrR
  have hc := hθ.continuousOn.mono hsub
  have hK := isCompact_closedBall (0 : ℂ) r
  have hvol : volume.real (closedBall (0 : ℂ) r) = Real.pi * r ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall]; simp [hr.le]; ring
  -- the integral does not change when the disc is turned
  have hrot : ∀ t : ℝ, ∫ w in closedBall (0 : ℂ) r, θ (y + Complex.exp (t * Complex.I) * w) =
      ∫ z in closedBall y r, θ z := by
    intro t
    have hu : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hu0 := Complex.exp_ne_zero (t * Complex.I)
    have h1 : MeasurePreserving (fun w : ℂ => rotation (Circle.exp t) w) volume volume :=
      (rotation (Circle.exp t)).measurePreserving
    have h2 : MeasurePreserving (fun w : ℂ => y + rotation (Circle.exp t) w) volume volume :=
      (measurePreserving_add_left volume y).comp h1
    have h3 := h2.setIntegral_preimage_emb (((MeasurableEquiv.addLeft y).measurableEmbedding).comp
      (rotation (Circle.exp t)).toHomeomorph.measurableEmbedding) θ (closedBall y r)
    have h4 : (fun w : ℂ => y + rotation (Circle.exp t) w) ⁻¹' closedBall y r = closedBall 0 r := by
      ext w; simp
    rw [h4] at h3
    simpa [rotation_apply, Circle.coe_exp] using h3
  have hcirc : ∀ w ∈ closedBall (0 : ℂ) r, ∫ t in (0)..2 * Real.pi, θ (y + Complex.exp (t * Complex.I) * w) =
      2 * Real.pi * θ y := by
    intro w hw
    have hw' := mem_closedBall_zero_iff.1 hw
    have hm : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ * w ∈ closedBall y r := fun ζ hζ => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hζ)).trans hw'
    have h1 : DiffContOnCl ℂ (fun ζ => θ (y + ζ * w)) (ball 0 |1|) := by
      rw [abs_one]
      refine ⟨hθ.comp (by fun_prop) fun ζ hζ => hsub (hm ζ (ball_subset_closedBall hζ)), ?_⟩
      rw [closure_ball _ one_ne_zero]
      exact hc.comp (by fun_prop) hm
    have h2 := h1.circleAverage
    rw [Real.circleAverage_def] at h2
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, zero_mul, add_zero] at h2
    rw [← h2, Complex.real_smul, ← mul_assoc]
    have := Real.pi_ne_zero
    push_cast
    rw [mul_inv_cancel₀ (by simp [this]), one_mul]
  have hcont : ContinuousOn (fun x : ℝ × ℂ => θ (y + Complex.exp (x.1 * Complex.I) * x.2))
      (uIcc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) r) := by
    refine hc.comp (by fun_prop) fun x hx => ?_
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_closedBall_zero_iff.1 hx.2
  have hpi := Real.pi_pos
  have hswap : ∫ t in (0)..2 * Real.pi, ∫ w in closedBall (0 : ℂ) r, θ (y + Complex.exp (t * Complex.I) * w) =
      ∫ w in closedBall (0 : ℂ) r, ∫ t in (0)..2 * Real.pi, θ (y + Complex.exp (t * Complex.I) * w) := by
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine integral_integral_swap ?_
    have h1 : IntegrableOn (fun x : ℝ × ℂ => θ (y + Complex.exp (x.1 * Complex.I) * x.2))
        (Ioc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) r) := by
      refine (hcont.integrableOn_compact (isCompact_uIcc.prod hK)).mono_set (prod_mono ?_ subset_rfl)
      rw [uIcc_of_le (by positivity)]; exact Ioc_subset_Icc_self
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  simp only [hrot] at hswap
  rw [setIntegral_congr_fun measurableSet_closedBall hcirc, intervalIntegral.integral_const, setIntegral_const,
    hvol, sub_zero] at hswap
  have h2 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  apply mul_left_cancel₀ h2
  rw [Complex.real_smul, Complex.real_smul] at hswap
  rw [hswap]; push_cast; ring

theorem mean_le {θ : ℂ → ℂ} {y : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hθ : DifferentiableOn ℂ θ (ball y R)) :
    Real.pi * r ^ 2 * (‖θ y‖ + ‖1 - θ y‖ - 1) ≤ ∫ z in closedBall y r, (‖θ z‖ + ‖1 - θ z‖ - 1) := by
  have hunit : ∀ a : ℂ, ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * a = (‖a‖ : ℂ) := by
    intro a
    rcases eq_or_ne a 0 with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · refine ⟨(‖a‖ : ℂ) / a, ?_, div_mul_cancel₀ _ h⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  obtain ⟨u, hu, hu1⟩ := hunit (θ y)
  obtain ⟨v, hv, hv1⟩ := hunit (1 - θ y)
  have hsub : closedBall y r ⊆ ball y R := closedBall_subset_ball hrR
  have hc := hθ.continuousOn.mono hsub
  have hK := isCompact_closedBall y r
  have h1 := integral_closedBall hr hrR (θ := fun z => u * θ z + v * (1 - θ z) - 1)
    (((hθ.const_mul u).add (((differentiableOn_const 1).sub hθ).const_mul v)).sub_const 1)
  have h2 : (∫ z in closedBall y r, (u * θ z + v * (1 - θ z) - 1)).re =
      ∫ z in closedBall y r, (u * θ z + v * (1 - θ z) - 1).re := by
    refine (integral_re (𝕜 := ℂ) (f := fun z => u * θ z + v * (1 - θ z) - 1) ?_).symm
    exact ContinuousOn.integrableOn_compact hK (by fun_prop)
  rw [h1, hu1, hv1] at h2
  have h3 : (((Real.pi * r ^ 2 : ℝ) : ℂ) * ((‖θ y‖ : ℂ) + (‖1 - θ y‖ : ℂ) - 1)).re =
      Real.pi * r ^ 2 * (‖θ y‖ + ‖1 - θ y‖ - 1) := by
    rw [Complex.re_ofReal_mul]; simp
  rw [h3] at h2
  rw [h2]
  refine setIntegral_mono_on (ContinuousOn.integrableOn_compact hK (by fun_prop))
    (ContinuousOn.integrableOn_compact hK (by fun_prop)) measurableSet_closedBall fun z _ => ?_
  have h4 : (u * θ z).re ≤ ‖θ z‖ := (Complex.re_le_norm _).trans (by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hu)
  have h5 : (v * (1 - θ z)).re ≤ ‖1 - θ z‖ := (Complex.re_le_norm _).trans (by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hv)
  rw [Complex.sub_re, Complex.add_re, Complex.one_re]; linarith

theorem im_sq_le {w : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2) (h : ‖w‖ + ‖1 - w‖ - 1 ≤ ε) : |w.im| ≤ √ε := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Complex.sq_norm w
  have h2 := Complex.sq_norm (1 - w)
  rw [Complex.normSq_apply] at h1 h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h2
  have h3 := norm_nonneg w
  have h4 := norm_nonneg (1 - w)
  have h5 := norm_add_le w (1 - w)
  rw [add_sub_cancel, norm_one] at h5
  set a := ‖w‖
  set b := ‖1 - w‖
  have h6 : w.im ^ 2 = (a ^ 2 + b ^ 2) / 2 - ((a^2 - b^2) / 2) ^ 2 - 1/4 := by
    have : a ^ 2 - b ^ 2 = 2 * w.re - 1 := by linarith
    rw [this]; linarith
  have h7 : w.im ^ 2 = (((a + b) ^ 2 - 1) * (1 - (a - b) ^ 2)) / 4 := by rw [h6]; ring
  rw [h7]
  have h8 : 0 ≤ (a + b) ^ 2 - 1 := by nlinarith
  have h9 : (a + b) ^ 2 - 1 ≤ 4 * ε := by nlinarith
  nlinarith [sq_nonneg (a - b)]

/-- If `|θ| + |1 - θ| - 1` has a small mean over a disc, then `θ` is nearly constant. -/
theorem near_const {θ : ℂ → ℂ} {p : ℂ} {ρ R ε : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hθ : DifferentiableOn ℂ θ (ball p R)) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hi : ∫ z in closedBall p ρ, (‖θ z‖ + ‖1 - θ z‖ - 1) ≤ ε * (Real.pi * (ρ / 2) ^ 2)) :
    ∀ s, ‖s - p‖ ≤ ρ / 4 → ‖θ s - θ p‖ ≤ 4 * √ε := by
  have hpi := Real.pi_pos
  have hsub : closedBall p ρ ⊆ ball p R := closedBall_subset_ball hρR
  have h0 : ∀ z, 0 ≤ ‖θ z‖ + ‖1 - θ z‖ - 1 := fun z => by
    have := norm_add_le (θ z) (1 - θ z); rw [add_sub_cancel, norm_one] at this; linarith
  have him : ∀ y ∈ ball p (ρ / 2), |(θ y).im| ≤ √ε := by
    intro y hy
    rw [mem_ball] at hy
    refine im_sq_le hε.le hε2 ?_
    have hs1 : ball y (R - ρ / 2) ⊆ ball p R := ball_subset_ball' (by linarith)
    have hs2 : closedBall y (ρ / 2) ⊆ closedBall p ρ := closedBall_subset_closedBall' (by linarith)
    have h1 := mean_le (half_pos hρ) (by linarith) (hθ.mono hs1)
    have h2 : ∫ z in closedBall y (ρ / 2), (‖θ z‖ + ‖1 - θ z‖ - 1) ≤
        ∫ z in closedBall p ρ, (‖θ z‖ + ‖1 - θ z‖ - 1) := by
      refine setIntegral_mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_)
        (Eventually.of_forall h0) hs2.eventuallyLE
      have := hθ.continuousOn.mono hsub
      fun_prop
    have h3 : 0 < Real.pi * (ρ / 2) ^ 2 := by positivity
    have h4 := (h1.trans h2).trans hi
    rw [mul_comm ε] at h4
    exact le_of_mul_le_mul_left h4 h3
  intro s hs
  have hse : 0 < √ε := Real.sqrt_pos.2 hε
  have hp := mem_ball_self (x := p) (half_pos hρ)
  have hm : ∀ x ∈ ball (0 : ℂ) (ρ / 2), p + x ∈ ball p (ρ / 2) := fun x hx => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hx
  have key := Complex.borelCaratheodory_zero (f := fun x => -Complex.I * (θ (p + x) - θ p)) (z := s - p)
    (M := 2 * √ε) (R := ρ / 2) (by positivity)
    ((((hθ.comp (by fun_prop) fun x hx => ball_subset_ball (by linarith) (hm x hx))).sub_const _).const_mul _)
    (fun x hx => by
      show (-Complex.I * (θ (p + x) - θ p)).re ≤ _
      have h1 := abs_le.1 (him _ (hm x hx))
      have h2 := abs_le.1 (him _ hp)
      simp; linarith) (half_pos hρ) (by rw [mem_ball_zero_iff]; linarith) (by simp)
  simp only [add_sub_cancel, norm_mul, norm_neg, Complex.norm_I, one_mul] at key
  refine key.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (s - p)]

/-- The same for the ratio of two functions, away from a possible pole of both at the center. -/
theorem ratio_near_const {q₀ q θ : ℂ → ℂ} {p : ℂ} {ρ R μ B ε : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hθ : DifferentiableOn ℂ θ (ball p R)) (hq : ∀ s ∈ closedBall p ρ, s ≠ p → q s = θ s * q₀ s)
    (hμ : 0 < μ) (hμq : ∀ s ∈ closedBall p ρ, s ≠ p → μ ≤ ‖q₀ s‖)
    (hc : ContinuousOn q₀ (closedBall p ρ \ {p}))
    (hB : ∀ K ⊆ closedBall p ρ, IsCompact K → p ∉ K → ∫ z in K, (‖q z‖ + ‖q₀ z - q z‖ - ‖q₀ z‖) ≤ B)
    (hε : 0 < ε) (hε2 : ε ≤ 2) (hBε : B ≤ μ * (ε * (Real.pi * (ρ / 2) ^ 2))) :
    ∀ s, ‖s - p‖ ≤ ρ / 4 → ‖θ s - θ p‖ ≤ 4 * √ε := by
  refine near_const hρ hρR hθ hε hε2 ?_
  set h : ℂ → ℝ := fun z => ‖θ z‖ + ‖1 - θ z‖ - 1 with hh
  have h0 : ∀ z, 0 ≤ h z := fun z => by
    have := norm_add_le (θ z) (1 - θ z); rw [add_sub_cancel, norm_one] at this; simp only [hh]; linarith
  have hK := isCompact_closedBall p ρ
  have hhc : ContinuousOn h (closedBall p ρ) := by
    have := hθ.continuousOn.mono (closedBall_subset_ball hρR); fun_prop
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn hhc
  have key : ∀ η ∈ Ioo 0 ρ, ∫ z in closedBall p ρ, h z ≤ ε * (Real.pi * (ρ / 2) ^ 2) + H * (Real.pi * η ^ 2) := by
    intro η hη
    have hs : ball p η ⊆ closedBall p ρ := ball_subset_closedBall.trans (closedBall_subset_closedBall hη.2.le)
    have hKc : IsCompact (closedBall p ρ \ ball p η) := hK.diff isOpen_ball
    have hpK : p ∉ closedBall p ρ \ ball p η := fun hp => hp.2 (mem_ball_self hη.1)
    have h1 : ∫ z in closedBall p ρ \ ball p η, h z ≤ ε * (Real.pi * (ρ / 2) ^ 2) := by
      have h2 := hB _ sdiff_subset hKc hpK
      have h3 : μ * ∫ z in closedBall p ρ \ ball p η, h z ≤
          ∫ z in closedBall p ρ \ ball p η, (‖q z‖ + ‖q₀ z - q z‖ - ‖q₀ z‖) := by
        rw [← integral_const_mul]
        have hne : ∀ z ∈ closedBall p ρ \ ball p η, z ≠ p := fun z hz e => hpK (e ▸ hz)
        have hqc : ContinuousOn q₀ (closedBall p ρ \ ball p η) := hc.mono fun z hz => ⟨hz.1, hne z hz⟩
        have hθc : ContinuousOn θ (closedBall p ρ \ ball p η) :=
          hθ.continuousOn.mono (sdiff_subset.trans (closedBall_subset_ball hρR))
        have e : ∀ z ∈ closedBall p ρ \ ball p η, ‖q z‖ + ‖q₀ z - q z‖ - ‖q₀ z‖ = h z * ‖q₀ z‖ := by
          intro z hz
          rw [hq z hz.1 (hne z hz), show q₀ z - θ z * q₀ z = (1 - θ z) * q₀ z by ring, norm_mul, norm_mul]
          simp only [hh]; ring
        rw [setIntegral_congr_fun hKc.measurableSet e]
        have hhc' := hhc.mono (sdiff_subset (s := closedBall p ρ) (t := ball p η))
        refine setIntegral_mono_on (ContinuousOn.integrableOn_compact hKc (by fun_prop))
          (ContinuousOn.integrableOn_compact hKc (by fun_prop)) hKc.measurableSet fun z hz => ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hμq z hz.1 (hne z hz)) (h0 z)
      exact le_of_mul_le_mul_left ((h3.trans h2).trans hBε) hμ
    have hint := hhc.integrableOn_compact hK (μ := volume)
    have h4 : ∫ z in ball p η, h z ≤ H * (Real.pi * η ^ 2) := by
      have hvol : volume.real (ball p η) = Real.pi * η ^ 2 := by
        rw [Measure.real, Complex.volume_ball]; simp [hη.1.le]; ring
      have h5 : ∫ _ in ball p η, H = H * (Real.pi * η ^ 2) := by
        rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      rw [← h5]
      refine setIntegral_mono_on (hint.mono_set hs) (integrableOn_const (by finiteness)) measurableSet_ball fun z hz => ?_
      exact (le_abs_self _).trans (hH z (hs hz))
    have h6 := integral_inter_add_sdiff (μ := volume) (f := h) (s := closedBall p ρ) (t := ball p η) measurableSet_ball hint
    rw [inter_eq_self_of_subset_right hs] at h6
    linarith
  have hlim : Tendsto (fun η : ℝ => ε * (Real.pi * (ρ / 2) ^ 2) + H * (Real.pi * η ^ 2)) (𝓝[>] 0)
      (𝓝 (ε * (Real.pi * (ρ / 2) ^ 2) + H * (Real.pi * 0 ^ 2))) :=
    ((by fun_prop : Continuous fun η : ℝ => ε * (Real.pi * (ρ / 2) ^ 2) + H * (Real.pi * η ^ 2)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT hρ] with η hη using key η hη)
  simpa using this

theorem lower_off_zeros_aux {R M : ℝ} (hR : 0 < R) (n : ℕ) : ∀ (F : ℂ → ℂ) (m : ℝ),
    DifferentiableOn ℂ F (ball 0 (4 * R)) → (∀ x ∈ closedBall (0 : ℂ) (3 * R), ‖F x‖ ≤ M) →
    0 < m → m ≤ ‖F 0‖ → M < (3 / 2) ^ n * m →
    ∃ B : Finset ℂ, B.card ≤ n ∧ ∀ x : ℂ, ‖x‖ ≤ R → ∀ d : ℝ, 0 < d → d ≤ 4 * R →
      (∀ z ∈ B, d ≤ ‖x - z‖) → (d / (4 * R)) ^ n * (m ^ 3 / (4 * M ^ 2)) ≤ ‖F x‖ := by
  classical
  induction n with
  | zero =>
    intro F m _ hM _ hm1 hlt
    have := hM 0 (mem_closedBall_self (by positivity))
    rw [pow_zero, one_mul] at hlt; linarith
  | succ n ih =>
    intro F m hF hM hm hm1 hlt
    have hmM : m ≤ M := hm1.trans (hM 0 (mem_closedBall_self (by positivity)))
    have hM0 : 0 < M := hm.trans_le hmM
    by_cases h : ∀ z ∈ ball (0 : ℂ) (2 * R), F z ≠ 0
    · refine ⟨∅, by simp, fun x hx d hd hd4 _ => ?_⟩
      have hs : ball (0 : ℂ) (2 * R) ⊆ ball 0 (4 * R) := ball_subset_ball (by linarith)
      have h1 := lower_bound (p := 0) (r := 2 * R) (κ := 1 / 2) (z := x) (by positivity) (hF.mono hs) h
        (fun z hz => hM z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))) hm hm1 (by norm_num)
        (by rw [sub_zero]; linarith)
      have h2 : Real.exp (-(2 * (1 / 2) / (1 - 1 / 2) * Real.log (2 * M / m))) = m ^ 2 / (4 * M ^ 2) := by
        rw [show -(2 * (1 / 2) / (1 - 1 / 2) * Real.log (2 * M / m)) =
          -(Real.log (2 * M / m) + Real.log (2 * M / m)) by norm_num; ring, Real.exp_neg, Real.exp_add,
          Real.exp_log (by positivity)]
        field_simp; norm_num
      rw [h2] at h1
      refine le_trans ?_ h1
      calc (d / (4 * R)) ^ (n + 1) * (m ^ 3 / (4 * M ^ 2)) ≤ 1 * (m ^ 3 / (4 * M ^ 2)) := by
            gcongr
            exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 hd4)
        _ = m * (m ^ 2 / (4 * M ^ 2)) := by ring
        _ ≤ _ := by gcongr
    · push Not at h
      obtain ⟨z, hz, hz0⟩ := h
      rw [mem_ball_zero_iff] at hz
      have hzne : z ≠ 0 := by
        rintro rfl; rw [hz0, norm_zero] at hm1; linarith
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hzne
      set A : ℝ := 3 * R with hA
      have hA0 : 0 < A := by positivity
      set F₁ : ℂ → ℂ := fun x => dslope F z x * (((A : ℂ) ^ 2 - starRingEnd ℂ z * x) / A) with hF₁
      have hzb : ball (0 : ℂ) (4 * R) ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)
      have hds : DifferentiableOn ℂ (dslope F z) (ball 0 (4 * R)) := (Complex.differentiableOn_dslope hzb).2 hF
      have hFz : ∀ x, F x = (x - z) * dslope F z x := by
        intro x
        have := sub_smul_dslope F z x
        rw [hz0, sub_zero, smul_eq_mul] at this; exact this.symm
      have hF₁d : DifferentiableOn ℂ F₁ (ball 0 (4 * R)) := by
        refine hds.mul ?_; fun_prop
      have hsph : ∀ x : ℂ, ‖x‖ = A → ‖(A : ℂ) ^ 2 - starRingEnd ℂ z * x‖ = A * ‖x - z‖ := by
        intro x hx
        have h1 : (A : ℂ) ^ 2 = starRingEnd ℂ x * x := by
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hx]; push_cast; ring
        rw [h1, ← sub_mul, ← map_sub, norm_mul, RCLike.norm_conj, hx, mul_comm]
      have hF₁M : ∀ x ∈ closedBall (0 : ℂ) A, ‖F₁ x‖ ≤ M := by
        intro x hx
        refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 A) isBounded_ball
          (DifferentiableOn.diffContOnCl ?_) (fun w hw => ?_) (by rwa [closure_ball _ hA0.ne'])
        · rw [closure_ball _ hA0.ne']; exact hF₁d.mono (closedBall_subset_ball (by linarith))
        · rw [frontier_ball _ hA0.ne', mem_sphere_zero_iff_norm] at hw
          have h1 := hM w (by rw [mem_closedBall_zero_iff, hw])
          rw [hFz w, norm_mul] at h1
          have h2 := hsph w hw
          show ‖dslope F z w * (((A : ℂ) ^ 2 - starRingEnd ℂ z * w) / A)‖ ≤ M
          rw [norm_mul, norm_div, h2, Complex.norm_real, Real.norm_of_nonneg hA0.le,
            mul_div_cancel_left₀ _ hA0.ne']; linarith
      have hF₁0 : 3 / 2 * m ≤ ‖F₁ 0‖ := by
        show _ ≤ ‖dslope F z 0 * (((A : ℂ) ^ 2 - starRingEnd ℂ z * 0) / A)‖
        have h1 : ((A : ℂ) ^ 2 - starRingEnd ℂ z * 0) / A = A := by
          have : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
          field_simp; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
        have h2 := hm1
        rw [hFz 0, zero_sub, norm_mul, norm_neg] at h2
        have h3 := norm_nonneg (dslope F z 0)
        rw [hA]; nlinarith
      obtain ⟨B, hB, hB1⟩ := ih F₁ (3 / 2 * m) hF₁d hF₁M (by positivity) hF₁0 (by
        rw [pow_succ] at hlt; linarith)
      refine ⟨insert z B, (Finset.card_insert_le _ _).trans (by omega), fun x hx d hd hd4 hdB => ?_⟩
      have h1 := hB1 x hx d hd hd4 fun w hw => hdB w (Finset.mem_insert_of_mem hw)
      have h2 := hdB z (Finset.mem_insert_self _ _)
      have h3 : ‖(A : ℂ) ^ 2 - starRingEnd ℂ z * x‖ ≤ 4 * R * A := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hA0.le, hA]
        nlinarith [norm_nonneg x]
      have h4 : ‖F₁ x‖ ≤ ‖dslope F z x‖ * (4 * R) := by
        show ‖dslope F z x * (((A : ℂ) ^ 2 - starRingEnd ℂ z * x) / A)‖ ≤ _
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hA0.le]
        gcongr
        rwa [div_le_iff₀ hA0]
      rw [hFz x, norm_mul, pow_succ]
      have h5 : d / (4 * R) * ‖F₁ x‖ ≤ ‖x - z‖ * ‖dslope F z x‖ := by
        calc _ ≤ d / (4 * R) * (‖dslope F z x‖ * (4 * R)) := by gcongr
          _ = d * ‖dslope F z x‖ := by field_simp
          _ ≤ _ := by gcongr
      refine le_trans ?_ h5
      rw [mul_right_comm, mul_comm]
      gcongr
      refine le_trans ?_ h1
      gcongr
      linarith

/-- **Lower bound away from few points.**  A holomorphic function on a disc that is at most `M` and at
least one at the center is bounded below away from at most `n` points, where `M < (3 / 2) ^ n`. -/
theorem lower_off_zeros {R M : ℝ} (hR : 0 < R) {n : ℕ} (hn : M < (3 / 2) ^ n) {F : ℂ → ℂ} {p : ℂ}
    (hF : DifferentiableOn ℂ F (ball p (4 * R))) (hM : ∀ x ∈ closedBall p (3 * R), ‖F x‖ ≤ M)
    (h1 : 1 ≤ ‖F p‖) :
    ∃ B : Finset ℂ, B.card ≤ n ∧ ∀ x : ℂ, ‖x - p‖ ≤ R → ∀ d : ℝ, 0 < d → d ≤ 4 * R →
      (∀ z ∈ B, d ≤ ‖x - z‖) → (d / (4 * R)) ^ n * (1 / (4 * M ^ 2)) ≤ ‖F x‖ := by
  classical
  obtain ⟨B, hB, hB1⟩ := lower_off_zeros_aux hR n (fun x => F (p + x)) 1
    (hF.comp (by fun_prop) fun x hx => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hx)
    (fun x hx => hM _ (by rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact mem_closedBall_zero_iff.1 hx))
    one_pos (by simpa using h1) (by rwa [mul_one])
  refine ⟨B.image (p + ·), Finset.card_image_le.trans hB, fun x hx d hd hd4 hdB => ?_⟩
  have := hB1 (x - p) hx d hd hd4 fun z hz => by
    have := hdB (p + z) (Finset.mem_image_of_mem _ hz)
    rwa [show x - (p + z) = x - p - z by ring] at this
  rw [one_pow] at this
  simpa using this

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

/-- Pulling back a quadratic differential. -/
noncomputable def pull (Q g : ℂ → ℂ) (s : ℂ) : ℂ := deriv g s ^ 2 * Q (g s)

/-- Along an inverse branch the mass that is lost is the defect. -/
theorem Marks.pull_step (h : Marks c σ β a b) (h0 : ∑ i, a i = 0) {g k : ℂ → ℂ} {s : ℂ}
    (hk : DifferentiableAt ℂ k s) (hkg : ∀ᶠ t in 𝓝 s, k t ^ 2 + c = g t) (hb : ∀ i, g s ≠ b i) :
    ‖pull (diff β a b) k s‖ + ‖pull (diff β a b) g s - pull (diff β a b) k s‖ - ‖pull (diff β a b) g s‖ =
      ‖deriv k s‖ ^ 2 * defect β a b c (k s) := by
  have hgs : g s = k s ^ 2 + c := hkg.self_of_nhds.symm
  have hd : deriv g s = 2 * k s * deriv k s := by
    have h1 := (hk.hasDerivAt.pow 2).add_const c
    have h2 := h1.congr_of_eventuallyEq (f₁ := g) (by filter_upwards [hkg] with t ht using ht.symm)
    rw [h2.deriv]; push_cast; ring
  rw [hgs] at hb
  simp only [pull, defect]
  rw [hd, hgs]
  rcases eq_or_ne (k s) 0 with hk0 | hk0
  · rw [hk0]; simp; ring
  · have h1 := h.push h0 hk0 (fun i e => hb (σ i) (by rw [h.step, e]))
      (fun i e => hb (σ i) (by rw [h.step, e, neg_sq]))
    have h2 : (2 * k s) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hk0)
    rw [div_eq_iff h2] at h1
    have h3 : (2 * k s * deriv k s) ^ 2 * diff β a b (k s ^ 2 + c) - deriv k s ^ 2 * diff β a b (k s) =
        deriv k s ^ 2 * diff β a b (-k s) := by linear_combination -(deriv k s ^ 2) * h1
    rw [h3]; simp only [norm_mul, norm_pow, Complex.norm_two]; ring

theorem defect_continuousOn_comp (h : Marks c σ β a b) {g : ℂ → ℂ} {K : Set ℂ}
    (hg : ContinuousOn g K) (hb : ∀ s ∈ K, ∀ i, g s ^ 2 + c ≠ b i) :
    ContinuousOn (fun s => defect β a b c (g s)) K := by
  refine continuousOn_defect.comp hg fun s hs i => ⟨hb s hs i, fun e => hb s hs (σ i) (by rw [h.step, e]),
    fun e => hb s hs (σ i) (by rw [h.step, ← e, neg_sq])⟩

/-- Along a chain of inverse branches the total mass that is lost is at most the length of the chain
times the bound for one step. -/
theorem Marks.chain (h : Marks c σ β a b) (h0 : ∑ i, a i = 0) {L : ℝ}
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {g : ℕ → ℂ → ℂ} {m : ℕ} {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ∀ j ≤ m, DifferentiableOn ℂ (g j) U) (hs : ∀ j < m, ∀ s ∈ U, g (j + 1) s ^ 2 + c = g j s)
    (hi : ∀ j ≤ m, InjOn (g j) K) (hb : ∀ s ∈ K, ∀ i, g 0 s ≠ b i) :
    ∫ s in K, (‖pull (diff β a b) (g m) s‖ + ‖pull (diff β a b) (g 0) s - pull (diff β a b) (g m) s‖ -
      ‖pull (diff β a b) (g 0) s‖) ≤ m * L := by
  have hbj : ∀ j ≤ m, ∀ s ∈ K, ∀ i, g j s ≠ b i := by
    intro j
    induction j with
    | zero => exact fun _ => hb
    | succ j ih =>
      intro hj s hs' i e
      refine ih (by omega) s hs' (σ i) ?_
      rw [h.step, ← e, hs j (by omega) s (hKU hs')]
  have hc : ∀ j ≤ m, ContinuousOn (pull (diff β a b) (g j)) K := by
    intro j hj
    refine ContinuousOn.mul ((((hg j hj).deriv hU).continuousOn.mono hKU).pow 2) ?_
    exact (continuousOn_diff (s := {z | ∀ i, z ≠ b i}) fun z hz => hz).comp
      ((hg j hj).continuousOn.mono hKU) (fun s hs' => hbj j hj s hs')
  set D : ℕ → ℂ → ℝ := fun j s => ‖deriv (g (j + 1)) s‖ ^ 2 * defect β a b c (g (j + 1) s) with hD
  have hstep : ∀ j < m, ∀ s ∈ K, ‖pull (diff β a b) (g (j + 1)) s‖ +
      ‖pull (diff β a b) (g j) s - pull (diff β a b) (g (j + 1)) s‖ - ‖pull (diff β a b) (g j) s‖ = D j s := by
    intro j hj s hs'
    refine h.pull_step h0 ((hg (j + 1) (by omega)).differentiableAt (hU.mem_nhds (hKU hs'))) ?_
      (hbj j (by omega) s hs')
    filter_upwards [hU.mem_nhds (hKU hs')] with t ht using hs j hj t ht
  have hDc : ∀ j < m, ContinuousOn (D j) K := by
    intro j hj
    refine ContinuousOn.congr ?_ fun s hs' => (hstep j hj s hs').symm
    have h1 := hc j (by omega); have h2 := hc (j + 1) (by omega)
    fun_prop
  have hDi : ∀ j < m, ∫ s in K, D j s ≤ L := by
    intro j hj
    have h1 := integral_image (f := g (j + 1)) (f' := deriv (g (j + 1))) (s := K) hK.measurableSet
      (fun z hz => ((hg (j + 1) (by omega)).differentiableAt (hU.mem_nhds (hKU hz))).hasDerivAt)
      (hi (j + 1) (by omega)) (defect β a b c)
    rw [← h1]
    refine hL _ (hK.image_of_continuousOn ((hg (j + 1) (by omega)).continuousOn.mono hKU)) ?_
    rintro _ ⟨s, hs', rfl⟩ i
    rw [hs j hj s (hKU hs')]; exact hbj j (by omega) s hs' i
  have hpt : ∀ n ≤ m, ∀ s ∈ K, ‖pull (diff β a b) (g n) s‖ +
      ‖pull (diff β a b) (g 0) s - pull (diff β a b) (g n) s‖ - ‖pull (diff β a b) (g 0) s‖ ≤
        ∑ j ∈ Finset.range n, D j s := by
    intro n
    induction n with
    | zero => intro _ s _; simp
    | succ n ih =>
      intro hn s hs'
      have h1 := ih (by omega) s hs'
      have h2 := hstep n (by omega) s hs'
      rw [Finset.sum_range_succ, ← h2]
      have h3 := norm_add_le (pull (diff β a b) (g 0) s - pull (diff β a b) (g n) s)
        (pull (diff β a b) (g n) s - pull (diff β a b) (g (n + 1)) s)
      rw [sub_add_sub_cancel] at h3; linarith
  have h1 := hc 0 (by omega); have h2 := hc m le_rfl
  calc _ ≤ ∫ s in K, ∑ j ∈ Finset.range m, D j s := by
        refine setIntegral_mono_on (ContinuousOn.integrableOn_compact hK (by fun_prop))
          (ContinuousOn.integrableOn_compact hK
            (continuousOn_finsetSum _ fun j hj => hDc j (Finset.mem_range.1 hj))) hK.measurableSet
          fun s hs' => hpt m le_rfl s hs'
    _ = ∑ j ∈ Finset.range m, ∫ s in K, D j s :=
        integral_finsetSum _ fun j hj => (hDc j (Finset.mem_range.1 hj)).integrableOn_compact hK
    _ ≤ ∑ j ∈ Finset.range m, L := Finset.sum_le_sum fun j hj => hDi j (Finset.mem_range.1 hj)
    _ = m * L := by simp

/-- At a point that goes to a mark, the pullback has a double pole with coefficient one. -/
theorem Marks.pull_pole (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) {g : ℂ → ℂ} {p : ℂ} (hg : AnalyticAt ℂ g p) {i : ι}
    (hp : g p = b i) (hd : deriv g p ≠ 0) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ E p = 1 ∧ ∀ᶠ s in 𝓝[≠] p, (s - p) ^ 2 * pull (diff β a b) g s = E s := by
  obtain ⟨G, hG, hG1, hGQ⟩ := h.exists_factor i
  obtain ⟨k, hk, hkg⟩ : ∃ k : ℂ → ℂ, AnalyticAt ℂ k p ∧ ∀ s, g s - b i = (s - p) * k s := by
    refine ⟨dslope g p, ?_, fun s => by rw [← hp]; have := sub_smul_dslope g p s; rw [smul_eq_mul] at this; exact this.symm⟩
    obtain ⟨U, hU, hUa⟩ := eventually_nhds_iff_ball.1 hg.eventually_analyticAt
    have h1 : DifferentiableOn ℂ g (ball p U) := fun z hz => (hUa z hz).differentiableAt.differentiableWithinAt
    exact ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hU))).2 h1).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self hU))
  have hkp : k p = deriv g p := by
    have h1 : HasDerivAt g (k p) p := by
      have h2 := (((hasDerivAt_id p).sub_const p).mul hk.differentiableAt.hasDerivAt).add_const (b i)
      simp only [id, one_mul, sub_self, zero_mul, add_zero] at h2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show g s = (s - p) * k s + b i
      rw [← hkg]; ring
    exact h1.deriv.symm
  have hkne : k p ≠ 0 := by rwa [hkp]
  refine ⟨fun s => (deriv g s / k s) ^ 2 * G (g s), ((hg.deriv.div hk hkne).pow 2).mul (hG.comp_of_eq hg hp), ?_, ?_⟩
  · simp only [hp, hG1, hβ, hkp, div_self hd]; norm_num
  have h1 : ∀ᶠ s in 𝓝[≠] p, k s ≠ 0 := (hk.continuousAt.eventually_ne hkne).filter_mono nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[≠] p) (𝓝[≠] (b i)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by rw [← hp]; exact hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs1 e
    have h3 := hkg s
    rw [show g s = b i from e, sub_self] at h3
    exact mul_ne_zero (sub_ne_zero.2 hs1) hs h3.symm
  filter_upwards [h1, h2.eventually hGQ, self_mem_nhdsWithin] with s hs1 hs2 hs3
  have hs4 : s - p ≠ 0 := sub_ne_zero.2 hs3
  rw [← hs2, pull, hkg]; field_simp

/-- The ratio of two pullbacks extends over such a point. -/
theorem Marks.ratio_at_pole (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) {g k : ℂ → ℂ} {p : ℂ} (hg : AnalyticAt ℂ g p)
    (hk : AnalyticAt ℂ k p) {i : ι} (hp : g p = b i) (hd : deriv g p ≠ 0) :
    ((∃ j, k p = b j) → deriv k p ≠ 0 →
      DifferentiableAt ℂ (Function.update (fun s => pull (diff β a b) k s / pull (diff β a b) g s) p 1) p) ∧
    ((∀ j, k p ≠ b j) →
      DifferentiableAt ℂ (Function.update (fun s => pull (diff β a b) k s / pull (diff β a b) g s) p 0) p) := by
  obtain ⟨E, hE, hE1, hEg⟩ := h.pull_pole hβ hg hp hd
  have hEne : E p ≠ 0 := by rw [hE1]; exact one_ne_zero
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩ hkd
    obtain ⟨E', hE', hE1', hEg'⟩ := h.pull_pole hβ hk hj hkd
    refine (hE'.div hE hEne).differentiableAt.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ s in 𝓝[≠] p, Function.update (fun s => pull (diff β a b) k s / pull (diff β a b) g s) p 1 s = E' s / E s := by
      filter_upwards [hEg, hEg', self_mem_nhdsWithin] with s h1 h2 h3
      rw [Function.update_of_ne h3, ← h1, ← h2, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.2 h3))]
    have h2 := eventually_nhdsWithin_iff.1 h1
    filter_upwards [h2] with s hs
    rcases eq_or_ne s p with rfl | hsp
    · simp [hE1, hE1']
    · exact hs hsp
  · intro hj
    have hka : AnalyticAt ℂ (pull (diff β a b) k) p :=
      (hk.deriv.pow 2).mul (AnalyticAt.comp_of_eq (g := diff β a b) (analyticOnNhd_diff (k p) (by rintro ⟨j, e⟩; exact hj j e.symm)) hk rfl)
    have hsq : AnalyticAt ℂ (fun s : ℂ => (s - p) ^ 2) p := by fun_prop
    refine ((hsq.mul hka).div hE hEne).differentiableAt.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ s in 𝓝[≠] p, Function.update (fun s => pull (diff β a b) k s / pull (diff β a b) g s) p 0 s =
        (s - p) ^ 2 * pull (diff β a b) k s / E s := by
      filter_upwards [hEg, self_mem_nhdsWithin] with s h1 h3
      rw [Function.update_of_ne h3, ← h1, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.2 h3))]
    have h2 := eventually_nhdsWithin_iff.1 h1
    filter_upwards [h2] with s hs
    rcases eq_or_ne s p with rfl | hsp
    · simp
    · exact hs hsp

/-- **Along a chain of inverse branches the ratio of the pullbacks is nearly constant** on discs where
the differential is not small. -/
theorem Marks.ratio_chain (h : Marks c σ β a b) (h0 : ∑ i, a i = 0) {L : ℝ}
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {g : ℕ → ℂ → ℂ} {m : ℕ} {p : ℂ} {ρ R μ ε : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hg : ∀ j ≤ m, DifferentiableOn ℂ (g j) (ball p R))
    (hs : ∀ j < m, ∀ s ∈ ball p R, g (j + 1) s ^ 2 + c = g j s)
    (hi : ∀ j ≤ m, InjOn (g j) (closedBall p ρ)) (hb : ∀ s ∈ ball p R, s ≠ p → ∀ i, g 0 s ≠ b i)
    (hμ : 0 < μ) (hμg : ∀ s ∈ ball p R, s ≠ p → μ ≤ ‖pull (diff β a b) (g 0) s‖)
    (hε : 0 < ε) (hε2 : ε ≤ 2) (hLε : m * L ≤ μ * (ε * (Real.pi * (ρ / 2) ^ 2)))
    {v : ℂ} (hv : DifferentiableAt ℂ
      (Function.update (fun s => pull (diff β a b) (g m) s / pull (diff β a b) (g 0) s) p v) p) :
    ∀ s, ‖s - p‖ ≤ ρ / 4 → s ≠ p → ‖pull (diff β a b) (g m) s / pull (diff β a b) (g 0) s - v‖ ≤ 4 * √ε := by
  have hbj : ∀ j ≤ m, ∀ s ∈ ball p R, s ≠ p → ∀ i, g j s ≠ b i := by
    intro j
    induction j with
    | zero => exact fun _ => hb
    | succ j ih =>
      intro hj s hs' hsp i e
      refine ih (by omega) s hs' hsp (σ i) ?_
      rw [h.step, ← e, hs j (by omega) s hs']
  have hd : ∀ j ≤ m, ∀ s ∈ ball p R, s ≠ p → DifferentiableAt ℂ (pull (diff β a b) (g j)) s := by
    intro j hj s hs' hsp
    have h1 := (hg j hj).analyticOnNhd isOpen_ball s hs'
    exact ((h1.deriv.pow 2).mul (AnalyticAt.comp_of_eq
      (analyticOnNhd_diff (g j s) (by rintro ⟨i, e⟩; exact hbj j hj s hs' hsp i e.symm)) h1 rfl)).differentiableAt
  have hne : ∀ s ∈ ball p R, s ≠ p → pull (diff β a b) (g 0) s ≠ 0 := fun s hs' hsp e => by
    have := hμg s hs' hsp; rw [e, norm_zero] at this; linarith
  have hsub := closedBall_subset_ball (x := p) hρR
  set θ := Function.update (fun s => pull (diff β a b) (g m) s / pull (diff β a b) (g 0) s) p v with hθ
  have hθd : DifferentiableOn ℂ θ (ball p R) := by
    intro s hs'
    rcases eq_or_ne s p with rfl | hsp
    · exact hv.differentiableWithinAt
    · refine (((hd m le_rfl s hs' hsp).div (hd 0 (by omega) s hs' hsp) (hne s hs' hsp)).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hsp] with t ht
      rw [hθ, Function.update_of_ne ht]; rfl
  have key := ratio_near_const (q₀ := pull (diff β a b) (g 0)) (q := pull (diff β a b) (g m)) hρ hρR hθd
    (fun s hs' hsp => by rw [hθ, Function.update_of_ne hsp, div_mul_cancel₀ _ (hne s (hsub hs') hsp)])
    hμ (fun s hs' hsp => hμg s (hsub hs') hsp)
    (fun s hs' => (hd 0 (by omega) s (hsub hs'.1) hs'.2).continuousAt.continuousWithinAt)
    (fun K hKs hK hpK => h.chain h0 hL isOpen_ball hK (hKs.trans hsub) hg hs (fun j hj => (hi j hj).mono hKs)
      fun s hs' => hb s (hsub (hKs hs')) fun e => hpK (e ▸ hs')) hε hε2 hLε
  intro s hs' hsp
  have := key s hs'
  rwa [hθ, Function.update_of_ne hsp, Function.update_self] at this

end

theorem exists_avoid (B : Finset ℂ) {N : ℕ} (hB : B.card ≤ N) (bad : ℕ → ℂ → Prop)
    (h : ∀ z, ∀ j ≤ N, ∀ k ≤ N, bad j z → bad k z → j = k) : ∃ j ≤ N, ∀ z ∈ B, ¬ bad j z := by
  classical
  by_contra hcon
  push Not at hcon
  choose! f hf hf1 using hcon
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := B) (f := f) (by rw [Finset.card_range]; omega)
    fun j hj => hf j (by have := Finset.mem_range.1 hj; omega)
  rw [Finset.mem_range] at hx hy
  exact hne (h (f x) x (by omega) y (by omega) (hf1 x (by omega)) (by rw [he]; exact hf1 y (by omega)))

theorem sector_sep {T T' α β : ℝ} (hT : 0 ≤ T) (hαβ : |α - β| ≤ 1) :
    T * (|α - β| / 2) ≤ ‖(T : ℂ) * Complex.exp (α * Complex.I) - T' * Complex.exp (β * Complex.I)‖ := by
  have h1 : (T : ℂ) * Complex.exp (α * Complex.I) - T' * Complex.exp (β * Complex.I) =
      Complex.exp (β * Complex.I) * (T * Complex.exp ((α - β : ℝ) * Complex.I) - T') := by
    rw [mul_sub, mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have h2 : ((T : ℂ) * Complex.exp ((α - β : ℝ) * Complex.I) - T').im = T * Real.sin (α - β) := by
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
  rw [h2, abs_mul, abs_of_nonneg hT]
  refine mul_le_mul_of_nonneg_left ?_ hT
  have h3 : |Real.sin (α - β)| = Real.sin |α - β| := by
    rcases le_total 0 (α - β) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      rw [abs_of_nonneg h] at hαβ
      exact Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_gt_three])
    · rw [abs_of_nonpos h] at hαβ ⊢
      rw [Real.sin_neg, abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [Real.pi_gt_three])
  rw [h3]
  have h4 := Real.mul_le_sin (abs_nonneg (α - β)) (by linarith [Real.pi_gt_three])
  refine le_trans ?_ h4
  have h5 : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
  nlinarith [abs_nonneg (α - β)]

/-- Among few directions one is far from finitely many points. -/
theorem exists_ray (B : Finset ℂ) {N : ℕ} (hB : B.card ≤ N) {w V : ℂ} (hV : 1 ≤ ‖V‖) {T₀ η₁ δ : ℝ}
    (hT : 0 < T₀) (hη : 0 < η₁) (hη1 : N * η₁ ≤ 1) (hδ : 8 * δ ≤ T₀ * η₁) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ N * η₁ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ z ∈ B,
      2 * δ ≤ ‖w + T * Complex.exp (η * Complex.I) * V - z‖ := by
  obtain ⟨j, hj, h⟩ := exists_avoid B hB (fun j z => ∃ T : ℝ, T₀ ≤ T ∧
    ‖w + T * Complex.exp ((j * η₁ : ℝ) * Complex.I) * V - z‖ < 2 * δ) (by
      rintro z j hj k hk ⟨T, hT1, h1⟩ ⟨T', hT1', h2⟩
      by_contra hne
      have h3 : ‖((T : ℂ) * Complex.exp ((j * η₁ : ℝ) * Complex.I) -
          T' * Complex.exp ((k * η₁ : ℝ) * Complex.I)) * V‖ < 4 * δ := by
        have : ((T : ℂ) * Complex.exp ((j * η₁ : ℝ) * Complex.I) -
          T' * Complex.exp ((k * η₁ : ℝ) * Complex.I)) * V =
            (w + T * Complex.exp ((j * η₁ : ℝ) * Complex.I) * V - z) -
              (w + T' * Complex.exp ((k * η₁ : ℝ) * Complex.I) * V - z) := by ring
        rw [this]; linarith [norm_sub_le (w + T * Complex.exp ((j * η₁ : ℝ) * Complex.I) * V - z)
          (w + T' * Complex.exp ((k * η₁ : ℝ) * Complex.I) * V - z)]
      have hjk : (1 : ℝ) ≤ |(j : ℝ) - k| := by
        have h' : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (by omega)
        exact_mod_cast h'
      have hjk2 : |(j : ℝ) - k| ≤ N := by
        rw [abs_sub_le_iff]
        have : (j : ℝ) ≤ N := by exact_mod_cast hj
        have : (k : ℝ) ≤ N := by exact_mod_cast hk
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
      have e : |(j * η₁ : ℝ) - k * η₁| = |(j : ℝ) - k| * η₁ := by
        rw [← sub_mul, abs_mul, abs_of_pos hη]
      have h4 := sector_sep (T := T) (T' := T') (α := j * η₁) (β := k * η₁) (hT.le.trans hT1) (by
        rw [e]; exact (mul_le_mul_of_nonneg_right hjk2 hη.le).trans hη1)
      rw [norm_mul] at h3
      have h5 := norm_nonneg ((T : ℂ) * Complex.exp ((j * η₁ : ℝ) * Complex.I) -
        T' * Complex.exp ((k * η₁ : ℝ) * Complex.I))
      have h6 : T₀ * (η₁ / 2) ≤ T * (|(j : ℝ) * η₁ - k * η₁| / 2) := by
        rw [e]; exact mul_le_mul hT1 (by linarith [le_mul_of_one_le_left hη.le hjk]) (by positivity) (hT.le.trans hT1)
      nlinarith)
  refine ⟨j * η₁, by positivity, by gcongr, fun T hT1 z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  exact h z hz ⟨T, hT1, hlt⟩

/-- Among few circles one is far from finitely many points. -/
theorem exists_circle (B : Finset ℂ) {N : ℕ} (hB : B.card ≤ N) {w : ℂ} {V T₀ δ : ℝ} (hV : 1 ≤ V)
    (hT : 0 < T₀) (hδ : 4 * δ ≤ T₀ / (N + 1)) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ 2 * T₀ ∧ ∀ x : ℂ, ‖x - w‖ = T * V → ∀ z ∈ B, 2 * δ ≤ ‖x - z‖ := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨j, hj, h⟩ := exists_avoid B hB (fun j z => |‖z - w‖ - (T₀ + j * (T₀ / (N + 1))) * V| < 2 * δ) (by
      intro z j hj k hk h1 h2
      by_contra hne
      have hjk : (1 : ℝ) ≤ |(j : ℝ) - k| := by
        have h' : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (by omega)
        exact_mod_cast h'
      have h3 : |((j : ℝ) - k) * (T₀ / (N + 1)) * V| < 4 * δ := by
        have : ((j : ℝ) - k) * (T₀ / (N + 1)) * V = (‖z - w‖ - (T₀ + k * (T₀ / (N + 1))) * V) -
          (‖z - w‖ - (T₀ + j * (T₀ / (N + 1))) * V) := by ring
        rw [this]; linarith [abs_sub (‖z - w‖ - (T₀ + k * (T₀ / (N + 1))) * V)
          (‖z - w‖ - (T₀ + j * (T₀ / (N + 1))) * V)]
      have h4 : 0 < T₀ / (N + 1) := by positivity
      rw [abs_mul, abs_mul, abs_of_pos h4, abs_of_pos (by linarith : 0 < V)] at h3
      have h5 : T₀ / (N + 1) ≤ |(j : ℝ) - k| * (T₀ / (N + 1)) := le_mul_of_one_le_left h4.le hjk
      nlinarith)
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  refine ⟨T₀ + j * (T₀ / (N + 1)), by have : 0 ≤ j * (T₀ / (N + 1)) := by positivity
                                      linarith, ?_, fun x hx z hz => ?_⟩
  · have : j * (T₀ / (N + 1)) ≤ T₀ := by
      rw [mul_div_assoc', div_le_iff₀ hN]; nlinarith
    linarith
  · have h1 := h z hz
    push Not at h1
    rw [← hx] at h1
    refine h1.trans ?_
    have := abs_norm_sub_norm_le (z - w) (x - w)
    rwa [show z - w - (x - w) = -(x - z) by ring, norm_neg] at this

/-- A function that is nearly constant near each point of a path changes little along the path. -/
theorem along_path {θ : ℂ → ℂ} {γ : ℝ → ℂ} {u v K δ κ : ℝ} (huv : u ≤ v)
    (hγ : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, ‖γ s - γ t‖ ≤ K * |s - t|)
    (hθ : ∀ s ∈ Icc u v, ∀ z, ‖z - γ s‖ ≤ δ → ‖θ z - θ (γ s)‖ ≤ κ) {n : ℕ} (hn : 0 < n)
    (hK : K * (v - u) ≤ n * δ) : ‖θ (γ v) - θ (γ u)‖ ≤ n * κ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set p : ℕ → ℝ := fun j => u + j * ((v - u) / n) with hp
  have hmem : ∀ j ≤ n, p j ∈ Icc u v := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h1 : 0 ≤ (v - u) / n := div_nonneg (by linarith) hn'.le
    refine ⟨by simp only [hp]; nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
    have : (j : ℝ) * ((v - u) / n) ≤ n * ((v - u) / n) := by gcongr
    rw [mul_div_cancel₀ _ hn'.ne'] at this
    simp only [hp]; linarith
  have key : ∀ j ≤ n, ‖θ (γ (p j)) - θ (γ u)‖ ≤ j * κ := by
    intro j
    induction j with
    | zero => intro _; simp [hp]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hθ (p j) (hmem j (by omega)) (γ (p (j + 1))) (by
        refine (hγ _ (hmem _ hj) _ (hmem j (by omega))).trans ?_
        have e : p (j + 1) - p j = (v - u) / n := by simp only [hp]; push_cast; ring
        rw [e, abs_of_nonneg (div_nonneg (by linarith) hn'.le), mul_div_assoc', div_le_iff₀ hn']; linarith)
      calc _ = ‖(θ (γ (p (j + 1))) - θ (γ (p j))) + (θ (γ (p j)) - θ (γ u))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ κ + j * κ := add_le_add h2 h1
        _ = _ := by push_cast; ring
  have := key n le_rfl
  have e : p n = v := by simp only [hp]; rw [mul_div_cancel₀ _ hn'.ne']; ring
  rwa [e] at this

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

/-- A chain of inverse branches of `z ↦ z ^ 2 + c` on a ball. -/
structure Chain (c : ℂ) (J : ℕ → ℂ → ℂ) (n : ℕ) (r : ℝ) : Prop where
  diff : ∀ j ≤ n, DifferentiableOn ℂ (J j) (ball 0 r)
  step : ∀ j < n, ∀ x ∈ ball (0 : ℂ) r, J (j + 1) x ^ 2 + c = J j x

theorem Chain.mono {J : ℕ → ℂ → ℂ} {n m : ℕ} {r r' : ℝ} (h : Chain c J n r) (hm : m ≤ n) (hr : r' ≤ r) :
    Chain c J m r' :=
  ⟨fun j hj => (h.diff j (hj.trans hm)).mono (ball_subset_ball hr),
    fun j hj x hx => h.step j (hj.trans_le hm) x (ball_subset_ball hr hx)⟩

theorem Chain.eq_zero {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r) {x y : ℂ}
    (hx : x ∈ ball (0 : ℂ) r) (hy : y ∈ ball (0 : ℂ) r) : ∀ j ≤ n, J j x = J j y → J 0 x = J 0 y := by
  intro j
  induction j with
  | zero => exact fun _ e => e
  | succ j ih => intro hj e; exact ih (by omega) (by rw [← h.step j (by omega) x hx, ← h.step j (by omega) y hy, e])

theorem Chain.injOn {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r) (h0 : InjOn (J 0) (ball 0 r)) :
    ∀ j ≤ n, InjOn (J j) (ball 0 r) := fun j hj _ hx _ hy e => h0 hx hy (h.eq_zero hx hy j hj e)

theorem Chain.deriv_ne {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r)
    (h0 : ∀ x ∈ ball (0 : ℂ) r, deriv (J 0) x ≠ 0) : ∀ j ≤ n, ∀ x ∈ ball (0 : ℂ) r, deriv (J j) x ≠ 0 := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj x hx e
    refine ih (by omega) x hx ?_
    have h1 := (((h.diff (j + 1) hj).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.pow 2).add_const c
    have h2 := h1.congr_of_eventuallyEq (f₁ := J j) (by
      filter_upwards [isOpen_ball.mem_nhds hx] with t ht using (h.step j (by omega) t ht).symm)
    rw [h2.deriv, e, mul_zero]

/-- The chain on the double cover `x = xs + s ^ 2` of the ball, when the last map takes the critical
value at `xs`: there is one more inverse branch, and it is odd. -/
theorem Chain.exists_cover {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} {u S xs : ℂ} (hr : 0 < r) (hJ : Chain c J n r)
    (hJ0 : J 0 = fun x => u + S * x) (hS : S ≠ 0) (hxs : J n xs = c) (hxsb : xs ∈ ball (0 : ℂ) r) :
    ∃ g : ℕ → ℂ → ℂ, (∀ s, g 0 s = J 0 (xs + s ^ 2)) ∧ (∀ s, HasDerivAt (g 0) (S * (2 * s)) s) ∧
      (∀ j ≤ n + 1, ∀ U : Set ℂ, (∀ s ∈ U, xs + s ^ 2 ∈ ball (0 : ℂ) r) → DifferentiableOn ℂ (g j) U) ∧
      (∀ j < n + 1, ∀ s, xs + s ^ 2 ∈ ball (0 : ℂ) r → g (j + 1) s ^ 2 + c = g j s) ∧
      (∀ s, g n s = J n (xs + s ^ 2)) ∧ (∀ s, g (n + 1) (-s) = -g (n + 1) s) ∧
      ∀ s t, xs + s ^ 2 ∈ ball (0 : ℂ) r → xs + t ^ 2 ∈ ball (0 : ℂ) r → ∀ j ≤ n + 1,
        g j s = g j t → s = t ∨ s = -t := by
  have hJ0inj : InjOn (J 0) (ball 0 r) := by
    intro x _ y _ e
    rw [hJ0] at e
    exact mul_left_cancel₀ hS (add_left_cancel e)
  have hJ0d : ∀ x, HasDerivAt (J 0) S x := by
    intro x; rw [hJ0]
    have := ((hasDerivAt_id x).const_mul S).const_add u
    simpa using this
  have hdne := hJ.deriv_ne (fun x _ => by rw [(hJ0d x).deriv]; exact hS)
  have hinj := hJ.injOn hJ0inj
  obtain ⟨H, hHd, hHeq, hHne⟩ : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 r) ∧
      (∀ x, J n x - c = (x - xs) * H x) ∧ ∀ x ∈ ball (0 : ℂ) r, H x ≠ 0 := by
    have h1 : ∀ x, J n x - c = (x - xs) * dslope (J n) xs x := by
      intro x
      have := sub_smul_dslope (J n) xs x
      rw [smul_eq_mul, hxs] at this; exact this.symm
    refine ⟨dslope (J n) xs, (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hxsb)).2 (hJ.diff n le_rfl),
      h1, fun x hx => ?_⟩
    rcases eq_or_ne x xs with rfl | hne
    · rw [dslope_same]; exact hdne n le_rfl x hx
    · intro e
      have h2 := h1 x
      rw [e, mul_zero, sub_eq_zero, ← hxs] at h2
      exact hne (hinj n le_rfl hx hxsb h2)
  obtain ⟨k, hk, hk1⟩ := exists_sqrt hr hHd hHne
  obtain ⟨g, hgle, hglast⟩ : ∃ g : ℕ → ℂ → ℂ, (∀ j ≤ n, g j = fun s => J j (xs + s ^ 2)) ∧
      g (n + 1) = fun s => s * k (xs + s ^ 2) :=
    ⟨fun j s => if j ≤ n then J j (xs + s ^ 2) else s * k (xs + s ^ 2),
      fun j hj => by ext s; simp only [if_pos hj], by ext s; simp only [if_neg (by omega : ¬ n + 1 ≤ n)]⟩
  have hstep : ∀ j < n + 1, ∀ s, xs + s ^ 2 ∈ ball (0 : ℂ) r → g (j + 1) s ^ 2 + c = g j s := by
    intro j hj s hs
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [hgle j hjn.le, hgle (j + 1) hjn]; exact hJ.step j hjn _ hs
    · obtain rfl : j = n := by omega
      rw [hgle j le_rfl, hglast]
      have h1 := hHeq (xs + s ^ 2)
      have h2 := hk1 _ hs
      simp only
      rw [mul_pow, h2]
      rw [add_sub_cancel_left] at h1; linear_combination -h1
  have hg0 : ∀ s, g 0 s = J 0 (xs + s ^ 2) := fun s => by rw [hgle 0 (by omega)]
  refine ⟨g, hg0, fun s => ?_, fun j hj U hU => ?_, hstep, fun s => by rw [hgle n le_rfl],
    fun s => by rw [hglast]; simp only [neg_sq, neg_mul], ?_⟩
  · rw [hgle 0 (by omega), hJ0]
    have h1 := ((((hasDerivAt_id s).pow 2).const_add xs).const_mul S).const_add u
    refine h1.congr_deriv ?_
    simp
  · have hXd : DifferentiableOn ℂ (fun s : ℂ => xs + s ^ 2) U := by fun_prop
    rcases Nat.lt_or_ge n j with hjn | hjn
    · obtain rfl : j = n + 1 := by omega
      rw [hglast]; exact differentiableOn_id.mul (hk.comp hXd hU)
    · rw [hgle j hjn]; exact (hJ.diff j hjn).comp hXd hU
  · intro s t hs ht j hj e
    have key : ∀ j ≤ n + 1, g j s = g j t → g 0 s = g 0 t := by
      intro j
      induction j with
      | zero => exact fun _ e => e
      | succ j ih => intro hj e; exact ih (by omega) (by rw [← hstep j (by omega) s hs, ← hstep j (by omega) t ht, e])
    have h1 := key j hj e
    rw [hg0, hg0] at h1
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (add_left_cancel (hJ0inj hs ht h1))

end

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

/-- The sizes used for the path around a critical value. -/
structure Sizes (N : ℕ) (d R₀ r₁ T₀ η₁ δ ρ : ℝ) : Prop where
  R1 : 1 ≤ R₀
  d0 : 0 < d
  d1 : d ≤ 1
  r0 : 0 < r₁
  r1 : r₁ ≤ 1
  T0 : 0 < T₀
  η0 : 0 < η₁
  δ0 : 0 < δ
  ρ0 : 0 < ρ
  T4 : T₀ ≤ d / 4
  TR : T₀ * R₀ = d / 4
  ηN : (N + 1) * η₁ ≤ 1 / 32
  ηN1 : (N + 1) * η₁ * R₀ ≤ d * r₁ / 32
  ηN2 : (N + 1) * η₁ * R₀ ≤ r₁ / (32 * R₀)
  δη : 8 * δ = T₀ * η₁
  δT : δ ≤ T₀ / 256
  ρδ : 8 * R₀ * ρ = δ
  ρ8 : 8 * ρ ≤ δ
  ρr : ρ ≤ r₁ / (8 * R₀)

theorem sizes {N : ℕ} {d R₀ r₁ T₀ η₁ δ ρ : ℝ} (hR1 : 1 ≤ R₀) (hd : 0 < d) (hd1 : d ≤ 1) (hr1 : 0 < r₁) (hr11 : r₁ ≤ 1)
    (hT₀ : T₀ = d / (4 * R₀)) (hη₁ : η₁ = d * r₁ / (32 * R₀ ^ 2 * (N + 1))) (hδ : δ = T₀ * η₁ / 8)
    (hρ : ρ = δ / (8 * R₀)) : Sizes N d R₀ r₁ T₀ η₁ δ ρ := by
  have hR0 : 0 < R₀ := by linarith
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hTpos : 0 < T₀ := by rw [hT₀]; positivity
  have hηpos : 0 < η₁ := by rw [hη₁]; positivity
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hdr : d * r₁ ≤ 1 := by nlinarith
  have hdr' : d * r₁ ≤ r₁ := by nlinarith
  have hηN2 : (N + 1) * η₁ * R₀ = d * r₁ / (32 * R₀) := by rw [hη₁]; field_simp
  have hηN1 : (N + 1) * η₁ * R₀ ≤ d * r₁ / 32 := by
    rw [hηN2]; gcongr; linarith
  have hηN : (N + 1) * η₁ ≤ 1 / 32 := by
    have h1 : (N + 1) * η₁ ≤ (N + 1) * η₁ * R₀ := le_mul_of_one_le_right (by positivity) hR1
    linarith
  have hη32 : η₁ ≤ 1 / 32 := by
    have h1 : 0 ≤ N * η₁ := by positivity
    linarith [add_mul (N : ℝ) 1 η₁]
  have hT4 : T₀ ≤ d / 4 := by
    rw [hT₀]; gcongr; linarith
  have hδT : δ ≤ T₀ / 256 := by rw [hδ]; nlinarith
  have hρδ : 8 * R₀ * ρ = δ := by rw [hρ]; field_simp
  have hρ8 : 8 * ρ ≤ δ := by rw [← hρδ]; nlinarith
  refine ⟨hR1, hd, hd1, hr1, hr11, hTpos, hηpos, hδpos, hρpos, hT4, by rw [hT₀]; field_simp, hηN, hηN1, ?_,
    by rw [hδ]; ring, hδT, hρδ, hρ8, ?_⟩
  · rw [hηN2]; gcongr
  · have h1 : δ ≤ r₁ := by
      have h2 : η₁ ≤ r₁ := by
        have h3 : η₁ ≤ (N + 1) * η₁ * R₀ := by
          have h4 : 0 ≤ (N : ℝ) * η₁ := by positivity
          have h5 : (N + 1) * η₁ ≤ (N + 1) * η₁ * R₀ := le_mul_of_one_le_right (by positivity) hR1
          linarith [add_mul (N : ℝ) 1 η₁]
        linarith
      rw [hδ]; nlinarith
    rw [hρ]; gcongr

theorem cover_move {xs p s : ℂ} {t R₀ : ℝ} (hp : ‖p‖ ≤ R₀) (ht : t ≤ R₀) (hs : ‖s - p‖ ≤ t) :
    ‖(xs + s ^ 2) - (xs + p ^ 2)‖ ≤ 3 * R₀ * t := by
  have h1 : (xs + s ^ 2) - (xs + p ^ 2) = (s - p) * ((s - p) + 2 * p) := by ring
  have h2 : ‖(s - p) + 2 * p‖ ≤ 3 * R₀ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_two]; linarith
  rw [h1, norm_mul]
  calc _ ≤ t * (3 * R₀) := by gcongr; exact (norm_nonneg _).trans hs
    _ = _ := by ring

/-- What the double cover gives, collected. -/
structure Cover (c xs S : ℂ) (r : ℝ) (J₀ : ℂ → ℂ) (g : ℕ → ℂ → ℂ) (m : ℕ) : Prop where
  zero : ∀ s, g 0 s = J₀ (xs + s ^ 2)
  zero_deriv : ∀ s, HasDerivAt (g 0) (S * (2 * s)) s
  diff : ∀ j ≤ m, ∀ U : Set ℂ, (∀ s ∈ U, xs + s ^ 2 ∈ ball (0 : ℂ) r) → DifferentiableOn ℂ (g j) U
  step : ∀ j < m, ∀ s, xs + s ^ 2 ∈ ball (0 : ℂ) r → g (j + 1) s ^ 2 + c = g j s
  sgn : ∀ s t, xs + s ^ 2 ∈ ball (0 : ℂ) r → xs + t ^ 2 ∈ ball (0 : ℂ) r → ∀ j ≤ m, g j s = g j t → s = t ∨ s = -t

/-- Near a general point of the path the ratio is nearly constant. -/
theorem Marks.cover_const (h : Marks c σ β a b) (h0 : ∑ i, a i = 0) {L : ℝ}
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {J₀ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {m : ℕ} {r ρ₁ T μ ε : ℝ} {xs S p : ℂ} (hg : Cover c xs S r J₀ g m)
    (hJ0d : ∀ x, HasDerivAt J₀ S x) (hρ : 0 < ρ₁) (hp : T ≤ ‖p‖) (hT : 4 * ρ₁ ≤ T)
    (hin : ∀ s, ‖s - p‖ < 2 * ρ₁ → xs + s ^ 2 ∈ ball (0 : ℂ) r)
    (hb : ∀ s, ‖s - p‖ < 2 * ρ₁ → s ≠ p → (∀ i, J₀ (xs + s ^ 2) ≠ b i) ∧ μ ≤ ‖pull (diff β a b) J₀ (xs + s ^ 2)‖)
    (hμ : 0 < μ) (hε : 0 < ε) (hε2 : ε ≤ 2) (hs : m * L ≤ T ^ 2 * μ * (ε * (Real.pi * (ρ₁ / 2) ^ 2)))
    {v : ℂ} (hv : DifferentiableAt ℂ
      (Function.update (fun s => pull (diff β a b) (g m) s / pull (diff β a b) (g 0) s) p v) p) :
    ∀ s, ‖s - p‖ ≤ ρ₁ / 4 → s ≠ p → ‖pull (diff β a b) (g m) s / pull (diff β a b) (g 0) s - v‖ ≤ 4 * √ε := by
  have hpull : ∀ s, ‖pull (diff β a b) (g 0) s‖ = ‖2 * s‖ ^ 2 * ‖pull (diff β a b) J₀ (xs + s ^ 2)‖ := by
    intro s
    simp only [pull]
    rw [(hg.zero_deriv s).deriv, (hJ0d _).deriv, hg.zero]
    simp only [norm_mul, norm_pow]; ring
  have hTpos : 0 < T := by linarith
  have hball : ∀ s ∈ ball p (2 * ρ₁), ‖s - p‖ < 2 * ρ₁ := fun s hs => mem_ball_iff_norm.1 hs
  refine h.ratio_chain h0 hL hρ (by linarith : ρ₁ < 2 * ρ₁)
    (fun j hj => hg.diff j hj _ fun s hs => hin s (hball s hs))
    (fun j hj s hs => hg.step j hj s (hin s (hball s hs))) (fun j hj s hs t ht e => ?_)
    (fun s hs hsp i => by rw [hg.zero]; exact (hb s (hball s hs) hsp).1 i) (by positivity : 0 < T ^ 2 * μ)
    (fun s hs hsp => ?_) hε hε2 hs hv
  · rw [mem_closedBall_iff_norm] at hs ht
    rcases hg.sgn s t (hin s (by linarith)) (hin t (by linarith)) j hj e with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hs
      have h2 : -(2 * p) = (-t - p) + (t - p) := by ring
      have h3 := norm_add_le (-t - p) (t - p)
      rw [← h2, norm_neg, norm_mul, Complex.norm_two] at h3; linarith
  · rw [hpull]
    have h1 := (hb s (hball s hs) hsp).2
    have h2 : T ≤ ‖2 * s‖ := by
      rw [norm_mul, Complex.norm_two]
      have h3 := norm_sub_norm_le p s
      rw [norm_sub_rev] at h3; linarith [hball s hs]
    gcongr

end

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

theorem Cover.deriv_ne {J₀ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {m : ℕ} {r : ℝ} {xs S : ℂ} (hg : Cover c xs S r J₀ g m)
    (hS : S ≠ 0) {s : ℂ} (hs : s ≠ 0) (hsr : xs + s ^ 2 ∈ ball (0 : ℂ) r) : ∀ j ≤ m, deriv (g j) s ≠ 0 := by
  have ho : IsOpen {t : ℂ | xs + t ^ 2 ∈ ball (0 : ℂ) r} := isOpen_ball.preimage (by fun_prop)
  intro j
  induction j with
  | zero => intro _; rw [(hg.zero_deriv s).deriv]; exact mul_ne_zero hS (mul_ne_zero two_ne_zero hs)
  | succ j ih =>
    intro hj e
    refine ih (by omega) ?_
    have h1 := (((hg.diff (j + 1) hj _ fun t ht => ht).differentiableAt (ho.mem_nhds hsr)).hasDerivAt.pow 2).add_const c
    have h2 := h1.congr_of_eventuallyEq (f₁ := g j) (by
      filter_upwards [ho.mem_nhds hsr] with t ht using (hg.step j (by omega) t ht).symm)
    rw [h2.deriv, e, mul_zero]

theorem Cover.analyticAt {J₀ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {m : ℕ} {r : ℝ} {xs S : ℂ} (hg : Cover c xs S r J₀ g m)
    {s : ℂ} (hsr : xs + s ^ 2 ∈ ball (0 : ℂ) r) {j : ℕ} (hj : j ≤ m) : AnalyticAt ℂ (g j) s := by
  have ho : IsOpen {t : ℂ | xs + t ^ 2 ∈ ball (0 : ℂ) r} := isOpen_ball.preimage (by fun_prop)
  exact (hg.diff j hj _ fun t ht => ht).analyticOnNhd ho s hsr

omit [Fintype ι] in
theorem Marks.cover_off (h : Marks c σ β a b) {J₀ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {m : ℕ} {r : ℝ} {xs S : ℂ}
    (hg : Cover c xs S r J₀ g m) {s : ℂ} (hsr : xs + s ^ 2 ∈ ball (0 : ℂ) r) (h0 : ∀ i, g 0 s ≠ b i) :
    ∀ j ≤ m, ∀ i, g j s ≠ b i := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj i e
    refine ih (by omega) (σ i) ?_
    rw [h.step, ← e, hg.step j (by omega) s hsr]

theorem Marks.cover_diff (h : Marks c σ β a b) {J₀ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {m : ℕ} {r : ℝ} {xs S : ℂ}
    (hg : Cover c xs S r J₀ g m) {s : ℂ} (hsr : xs + s ^ 2 ∈ ball (0 : ℂ) r) (h0 : ∀ i, g 0 s ≠ b i)
    (hne : pull (diff β a b) (g 0) s ≠ 0) :
    DifferentiableAt ℂ (fun s => pull (diff β a b) (g m) s / pull (diff β a b) (g 0) s) s := by
  have h1 : ∀ j ≤ m, DifferentiableAt ℂ (pull (diff β a b) (g j)) s := fun j hj =>
    (((hg.analyticAt hsr hj).deriv.pow 2).mul (AnalyticAt.comp_of_eq (g := diff β a b)
      (analyticOnNhd_diff (g j s) (by rintro ⟨i, e⟩; exact h.cover_off hg hsr h0 j hj i e.symm))
        (hg.analyticAt hsr hj) rfl)).differentiableAt
  exact (h1 m le_rfl).div (h1 0 (by omega)) hne

/-- **A critical value cannot lie deep inside the domain of an inverse branch**, if little mass is
lost and the differential is not small away from few points.  Going around the critical value
exchanges two branches; one of them would carry all the mass and also none. -/
theorem Marks.no_critical_value (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) (h0 : ∑ i, a i = 0) {L : ℝ}
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {J : ℕ → ℂ → ℂ} {n : ℕ} {r R₀ d r₁ μ η₁ T₀ δ ρ : ℝ} {u S : ℂ} {N : ℕ} {B : Finset ℂ}
    (hJ : Chain c J n r) (hJ0 : J 0 = fun x => u + S * x) (hS : S ≠ 0) (hu : ∃ i, u = b i) (hJb : ∃ i, J n 0 = b i)
    {xs : ℂ} (hxs : J n xs = c) (hxs1 : 1 ≤ ‖xs‖) (hxsd : ‖xs‖ + d ≤ r) (hr : r ≤ R₀) (hB : B.card ≤ N)
    (hz : Sizes N d R₀ r₁ T₀ η₁ δ ρ) (hμ : 0 < μ)
    (hLB : ∀ x : ℂ, ‖x‖ ≤ R₀ → (∀ z ∈ B, δ ≤ ‖x - z‖) → (∀ i, J 0 x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) x‖)
    (hL0 : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ r₁ → (∀ i, J 0 x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) x‖)
    (hsmall : ((n + 1 : ℕ) : ℝ) * L ≤ T₀ ^ 2 * μ * ((ρ / (400 * R₀)) ^ 2 * (Real.pi * (ρ / 2) ^ 2))) : False := by
  have hR0 : 0 < R₀ := by linarith [hz.R1]
  have hR1 := hz.R1
  have hρ0 := hz.ρ0
  have hd := hz.d0
  have hr1 := hz.r0
  have hr11 := hz.r1
  have hT0 := hz.T0
  have hδ0 := hz.δ0
  have hrpos : 0 < r := by linarith
  have hr1r : r₁ ≤ r := by linarith
  have hxsb : xs ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hxsR : ‖xs‖ ≤ R₀ := by linarith
  obtain ⟨g, hg0, hg0d, hgd, hstep, hgn, hodd, hsgn⟩ := hJ.exists_cover hrpos hJ0 hS hxs hxsb
  have hC : Cover c xs S r (J 0) g (n + 1) := ⟨hg0, hg0d, hgd, hstep, hsgn⟩
  clear hg0d hgd hstep hsgn
  have hJ0d : ∀ x, HasDerivAt (J 0) S x := by
    intro x; rw [hJ0]
    have := ((hasDerivAt_id x).const_mul S).const_add u
    simpa using this
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (ρ / (400 * R₀)) ^ 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hρ1 : ρ ≤ 1 := by
    have h1 := hz.ρ8; have h2 := hz.δT; have h3 := hz.T4; have h4 := hz.d1; linarith
  have hsqrt : 4 * √ε = ρ / (100 * R₀) := by
    rw [hε, Real.sqrt_sq (by positivity)]; field_simp; norm_num
  have hε2 : ε ≤ 2 := by
    have h1 : ρ / (400 * R₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ ρ / (400 * R₀) := by positivity
    rw [hε]; nlinarith only [h1, h2]
  rw [← hε] at hsmall
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℂ → ℂ, Θ = fun s => pull (diff β a b) (g (n + 1)) s / pull (diff β a b) (g 0) s := ⟨_, rfl⟩
  -- near a general point of the path
  have key1 : ∀ p : ℂ, T₀ ≤ ‖p‖ → ‖p‖ ≤ R₀ → ‖xs + p ^ 2‖ + δ ≤ r → (∀ z ∈ B, 2 * δ ≤ ‖xs + p ^ 2 - z‖) →
      ∀ s, ‖s - p‖ ≤ ρ / 4 → ‖Θ s - Θ p‖ ≤ ρ / (100 * R₀) := by
    intro p hp hpR hpr hpB
    have hmv : ∀ s, ‖s - p‖ < 2 * ρ → ‖(xs + s ^ 2) - (xs + p ^ 2)‖ < δ := fun s hs => by
      have h1 := cover_move (xs := xs) hpR (t := 2 * ρ) (by linarith [hz.ρ8, hz.δT, hz.T4, hz.d1]) hs.le
      have h2 := hz.ρδ
      have h3 : 0 < R₀ * ρ := by positivity
      linarith only [h1, h2, h3]
    have hin : ∀ s, ‖s - p‖ < 2 * ρ → xs + s ^ 2 ∈ ball (0 : ℂ) r := fun s hs => by
      rw [mem_ball_zero_iff]
      have h1 := hmv s hs
      have h2 := norm_sub_norm_le (xs + s ^ 2) (xs + p ^ 2)
      linarith
    have hb : ∀ s, ‖s - p‖ < 2 * ρ → (∀ i, J 0 (xs + s ^ 2) ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) (xs + s ^ 2)‖ := by
      intro s hs
      refine hLB _ ((mem_ball_zero_iff.1 (hin s hs)).le.trans hr) fun z hz' => ?_
      have h1 := hmv s hs
      have h2 := hpB z hz'
      have h3 := norm_sub_norm_le (xs + p ^ 2 - z) (xs + s ^ 2 - z)
      rw [show xs + p ^ 2 - z - (xs + s ^ 2 - z) = -((xs + s ^ 2) - (xs + p ^ 2)) by ring, norm_neg] at h3
      linarith
    have hpp := hb p (by rw [sub_self, norm_zero]; linarith)
    have hpin := hin p (by rw [sub_self, norm_zero]; linarith)
    have hp0 : p ≠ 0 := by rintro rfl; rw [norm_zero] at hp; linarith
    have hne : pull (diff β a b) (g 0) p ≠ 0 := by
      have h1 := hpp.2
      have h2 : pull (diff β a b) (J 0) (xs + p ^ 2) ≠ 0 := fun e => by rw [e, norm_zero] at h1; linarith
      simp only [pull] at h2 ⊢
      rw [hC.zero, (hC.zero_deriv p).deriv]
      rw [(hJ0d _).deriv] at h2
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hS (mul_ne_zero two_ne_zero hp0))) (right_ne_zero_of_mul h2)
    have hv := h.cover_diff hC hpin (fun i => by rw [hC.zero]; exact hpp.1 i) hne
    have h4 := h.cover_const h0 hL hC hJ0d hρ0 hp (by have h1 := hz.ρ8; have h2 := hz.δT; linarith) hin
      (fun s hs _ => hb s hs) hμ hεpos hε2 hsmall
      (v := pull (diff β a b) (g (n + 1)) p / pull (diff β a b) (g 0) p)
      (by rw [Function.update_eq_self]; exact hv)
    intro s hs
    rcases eq_or_ne s p with rfl | hsp
    · rw [sub_self, norm_zero]; positivity
    · rw [hΘ, ← hsqrt]; exact h4 s hs hsp
  -- near the two points over the center
  obtain ⟨iu, hiu⟩ := hu
  have hJ00 : J 0 0 = b iu := by rw [hJ0]; simp [hiu]
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hrpos
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have key2 : ∀ p : ℂ, p ^ 2 = -xs → ∀ v : ℂ,
      ((∃ j, g (n + 1) p = b j) ∧ v = 1 ∨ (∀ j, g (n + 1) p ≠ b j) ∧ v = 0) →
      ∀ s, ‖s - p‖ ≤ r₁ / (32 * R₀) → s ≠ p → ‖Θ s - v‖ ≤ ρ / (100 * R₀) := by
    intro p hp v hv
    have hpn : ‖p‖ ^ 2 = ‖xs‖ := by rw [← norm_pow, hp, norm_neg]
    have hp1 : 1 ≤ ‖p‖ := by
      by_contra hlt; push Not at hlt
      nlinarith only [norm_nonneg p, hpn, hxs1, hlt]
    have hpR : ‖p‖ ≤ R₀ := by nlinarith only [hpn, hp1, hxsR]
    have hp0 : p ≠ 0 := by rintro rfl; rw [norm_zero] at hp1; linarith
    have hX0 : xs + p ^ 2 = 0 := by rw [hp]; ring
    set ρ₀ := r₁ / (8 * R₀) with hρ₀
    have hρ₀0 : 0 < ρ₀ := by positivity
    have hρ₀e : 8 * R₀ * ρ₀ = r₁ := by rw [hρ₀]; field_simp
    have hρ₀1 : 8 * ρ₀ ≤ 1 := by nlinarith only [hρ₀e, hR1, hρ₀0, hr11]
    have hmv : ∀ s, ‖s - p‖ < 2 * ρ₀ → ‖xs + s ^ 2‖ < r₁ := fun s hs => by
      have h1 := cover_move (xs := xs) hpR (t := 2 * ρ₀) (by linarith) hs.le
      rw [hX0, sub_zero] at h1
      have h3 : 0 < R₀ * ρ₀ := by positivity
      linarith only [h1, hρ₀e, h3]
    have hin : ∀ s, ‖s - p‖ < 2 * ρ₀ → xs + s ^ 2 ∈ ball (0 : ℂ) r := fun s hs => by
      rw [mem_ball_zero_iff]; linarith [hmv s hs]
    have hne0 : ∀ s, ‖s - p‖ < 2 * ρ₀ → s ≠ p → xs + s ^ 2 ≠ 0 := by
      intro s hs hsp e
      have h1 : s ^ 2 = p ^ 2 := by rw [hp]; linear_combination e
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
      · exact hsp h2
      · rw [h2, show -p - p = -(2 * p) by ring, norm_neg, norm_mul, Complex.norm_two] at hs; linarith
    have hpin : xs + p ^ 2 ∈ ball (0 : ℂ) r := by rw [hX0]; exact h0r
    have hg0p : g 0 p = b iu := by rw [hC.zero, hX0, hJ00]
    have hpole := h.ratio_at_pole hβ (hC.analyticAt hpin (by omega : 0 ≤ n + 1)) (hC.analyticAt hpin le_rfl)
      hg0p (hC.deriv_ne hS hp0 hpin 0 (by omega))
    have hv' : DifferentiableAt ℂ (Function.update
        (fun s => pull (diff β a b) (g (n + 1)) s / pull (diff β a b) (g 0) s) p v) p := by
      rcases hv with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact hpole.1 h1 (hC.deriv_ne hS hp0 hpin (n + 1) le_rfl)
      · exact hpole.2 h1
    have h4 := h.cover_const h0 hL hC hJ0d hρ₀0 hp1 (by linarith) hin
      (fun s hs hsp => hL0 _ (hne0 s hs hsp) (hmv s hs).le) hμ hεpos hε2 (hsmall.trans (by
        have h5 : T₀ ^ 2 ≤ 1 ^ 2 := by
          have := hz.T4; have := hz.d1; gcongr; linarith
        have h6 := hz.ρr
        have := Real.pi_pos
        gcongr)) hv'
    intro s hs hsp
    rw [hΘ, ← hsqrt]
    exact h4 s (hs.trans (le_of_eq (by rw [hρ₀]; field_simp; norm_num))) hsp
  -- the end points of the path
  obtain ⟨s₀, hs₀, hs₀b⟩ : ∃ s₀ : ℂ, s₀ ^ 2 = -xs ∧ ∃ j, g (n + 1) s₀ = b j := by
    obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (-xs) two_pos
    have hX0 : xs + s₀ ^ 2 = 0 := by rw [hs₀]; ring
    obtain ⟨i, hi⟩ := hJb
    have h1 := hC.step n (by omega) s₀ (by rw [hX0]; exact h0r)
    rw [hgn, hX0, hi, ← σ.apply_symm_apply i, h.step, add_left_inj] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact ⟨s₀, hs₀, _, h2⟩
    · exact ⟨-s₀, by rw [neg_sq, hs₀], σ.symm i, by rw [hodd, h2, neg_neg]⟩
  have hs₀b' : ∀ j, g (n + 1) (-s₀) ≠ b j := by
    obtain ⟨j, hj⟩ := hs₀b
    intro k hk
    rw [hodd, hj] at hk
    exact h.neg_notMem j ⟨k, hk.symm⟩
  have hs₀n : ‖s₀‖ ^ 2 = ‖xs‖ := by rw [← norm_pow, hs₀, norm_neg]
  have hs₀1 : 1 ≤ ‖s₀‖ := by
    by_contra hlt; push Not at hlt
    nlinarith only [norm_nonneg s₀, hs₀n, hxs1, hlt]
  have hs₀R : ‖s₀‖ ≤ R₀ := by nlinarith only [hs₀n, hs₀1, hxsR]
  -- choice of the direction and of the circle
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨η, hη0, hηN, hray⟩ := exists_ray B hB (w := xs) (V := -xs) (by rwa [norm_neg]) hT0 hz.η0
    (by have h1 := hz.ηN; have h2 := hz.η0; linarith [add_mul (N : ℝ) 1 η₁]) (δ := δ) hz.δη.le
  obtain ⟨T, hT1, hT2, hcirc⟩ := exists_circle B hB (w := xs) hxs1 hT0 (δ := δ) (by
    have h1 := hz.δη
    rw [le_div_iff₀ (by positivity)]
    have h2 : 4 * δ * (N + 1) = T₀ * ((N + 1) * η₁) / 2 := by linear_combination (N + 1) * h1 / 2
    rw [h2]; nlinarith only [hz.ηN, hT0])
  have hηR : η * R₀ ≤ d * r₁ / 32 := by
    refine le_trans ?_ hz.ηN1
    have := hz.η0
    gcongr; linarith
  have hηR2 : η * R₀ ≤ r₁ / (32 * R₀) := by
    refine le_trans ?_ hz.ηN2
    have := hz.η0
    gcongr; linarith
  have hdr : d * r₁ ≤ d := by nlinarith only [hd, hr11]
  have hTR := hz.TR
  have hT41 := hz.T4
  have hd1 := hz.d1
  have hδT := hz.δT
  have hTpos : 0 < T := hT0.trans_le hT1
  have hTle : T ≤ 1 := by linarith
  set τ₁ := √T with hτ₁
  have hτ1s : τ₁ ^ 2 = T := Real.sq_sqrt hTpos.le
  have hτ10 : 0 < τ₁ := Real.sqrt_pos.2 hTpos
  have hτ1T : T ≤ τ₁ := by nlinarith only [hτ1s, hτ10, hTle, hTpos]
  have hτ11 : τ₁ ≤ 1 := by nlinarith only [hτ1s, hτ10, hTle]
  set e := Complex.exp ((η / 2 : ℝ) * Complex.I) with he
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he2 : e ^ 2 = Complex.exp (η * Complex.I) := by
    rw [he, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have heη : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (t * Complex.I) - 1‖ ≤ t := by
    intro t ht
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rw [mul_comm]; simpa [abs_of_nonneg ht] using this
  -- the radial parts
  have hrad : ∀ q : ℂ, q ^ 2 = e ^ 2 * -xs → ‖q‖ = ‖s₀‖ → ∀ τ ∈ Icc τ₁ 1,
      ∀ s, ‖s - (τ : ℂ) * q‖ ≤ ρ / 4 → ‖Θ s - Θ ((τ : ℂ) * q)‖ ≤ ρ / (100 * R₀) := by
    intro q hq hqn τ hτ
    have hτ0 : 0 < τ := hτ10.trans_le hτ.1
    have hn : ‖(τ : ℂ) * q‖ = τ * ‖s₀‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le, hqn]
    have hsq : xs + ((τ : ℂ) * q) ^ 2 = xs + ((τ ^ 2 : ℝ) : ℂ) * Complex.exp (η * Complex.I) * -xs := by
      rw [mul_pow, hq, he2]; push_cast; ring
    have hT' : T₀ ≤ τ ^ 2 := by
      have : τ₁ ^ 2 ≤ τ ^ 2 := by gcongr; exact hτ.1
      linarith
    refine key1 _ ?_ ?_ ?_ ?_
    · rw [hn]; nlinarith only [hτ.1, hτ1T, hT1, hs₀1, hτ0]
    · rw [hn]; nlinarith only [hτ.2, hτ0, hs₀R, hs₀1]
    · rw [hsq]
      have h1 : xs + ((τ ^ 2 : ℝ) : ℂ) * Complex.exp (η * Complex.I) * -xs =
          ((1 - τ ^ 2 : ℝ) : ℂ) * xs - ((τ ^ 2 : ℝ) : ℂ) * (Complex.exp (η * Complex.I) - 1) * xs := by
        push_cast; ring
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith only [hτ.2, hτ0]
      have h2 : ‖((1 - τ ^ 2 : ℝ) : ℂ) * xs‖ ≤ ‖xs‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        nlinarith only [norm_nonneg xs, sq_nonneg τ]
      have h3 : ‖((τ ^ 2 : ℝ) : ℂ) * (Complex.exp (η * Complex.I) - 1) * xs‖ ≤ η * R₀ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc _ ≤ 1 * η * R₀ := by gcongr; exact heη η hη0
          _ = _ := by ring
      have h4 := norm_sub_le (((1 - τ ^ 2 : ℝ) : ℂ) * xs) (((τ ^ 2 : ℝ) : ℂ) * (Complex.exp (η * Complex.I) - 1) * xs)
      rw [h1]; linarith
    · rw [hsq]; exact hray _ hT'
  -- the circle
  have harc : ∀ t : ℝ, ∀ s, ‖s - Complex.exp (t * Complex.I) * ((τ₁ : ℂ) * (e * s₀))‖ ≤ ρ / 4 →
      ‖Θ s - Θ (Complex.exp (t * Complex.I) * ((τ₁ : ℂ) * (e * s₀)))‖ ≤ ρ / (100 * R₀) := by
    intro t
    have hn : ‖Complex.exp (t * Complex.I) * ((τ₁ : ℂ) * (e * s₀))‖ = τ₁ * ‖s₀‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, hen, Complex.norm_real,
        Real.norm_of_nonneg hτ10.le]; ring
    have hn2 : ‖(Complex.exp (t * Complex.I) * ((τ₁ : ℂ) * (e * s₀))) ^ 2‖ = T * ‖xs‖ := by
      rw [norm_pow, hn, mul_pow, hτ1s, hs₀n]
    refine key1 _ ?_ ?_ ?_ ?_
    · rw [hn]; nlinarith only [hτ1T, hT1, hs₀1, hτ10]
    · rw [hn]; nlinarith only [hτ11, hτ10, hs₀R, hs₀1]
    · have h1 := norm_add_le xs ((Complex.exp (t * Complex.I) * ((τ₁ : ℂ) * (e * s₀))) ^ 2)
      rw [hn2] at h1
      have h2 : T * ‖xs‖ ≤ 2 * T₀ * R₀ := by gcongr
      linarith
    · refine hcirc _ ?_
      rw [add_sub_cancel_left, hn2]
  -- the number of steps
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℕ, 0 < m ∧ 16 * R₀ ≤ m * ρ ∧ m * ρ ≤ 17 * R₀ := by
    refine ⟨⌈16 * R₀ / ρ⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
    · have := Nat.le_ceil (16 * R₀ / ρ)
      rwa [div_le_iff₀ hρ0] at this
    · have := Nat.ceil_lt_add_one (a := 16 * R₀ / ρ) (by positivity)
      have h2 : (16 * R₀ / ρ + 1) * ρ = 16 * R₀ + ρ := by field_simp
      nlinarith only [this, h2, hρ0, hρ1, hR1]
  have hqsq : (e * s₀) ^ 2 = e ^ 2 * -xs := by rw [mul_pow, hs₀]
  have hqn : ‖e * s₀‖ = ‖s₀‖ := by rw [norm_mul, hen, one_mul]
  have hlin : ∀ q : ℂ, ‖q‖ = ‖s₀‖ → ∀ s ∈ Icc τ₁ 1, ∀ t ∈ Icc τ₁ 1,
      ‖(s : ℂ) * q - (t : ℂ) * q‖ ≤ R₀ * |s - t| := by
    intro q hq s _ t _
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, hq, mul_comm, Real.norm_eq_abs]
    gcongr
  have hlen : R₀ * (1 - τ₁) ≤ m * (ρ / 4) := by nlinarith only [hm1, hτ10, hR0]
  have p1 := along_path (γ := fun τ => (τ : ℂ) * (e * s₀)) hτ11 (hlin _ hqn) (hrad _ hqsq hqn) hm0 hlen
  have p3 := along_path (γ := fun τ => (τ : ℂ) * -(e * s₀)) hτ11 (hlin _ (by rw [norm_neg, hqn]))
    (hrad _ (by rw [neg_sq, hqsq]) (by rw [norm_neg, hqn])) hm0 hlen
  have p2 := along_path (γ := fun t => Complex.exp (t * Complex.I) * ((τ₁ : ℂ) * (e * s₀))) (K := R₀)
    Real.pi_pos.le (fun s _ t _ => by
      rw [← sub_mul, norm_mul, norm_mul, hqn, Complex.norm_real, Real.norm_of_nonneg hτ10.le]
      have h1 : ‖Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I)‖ ≤ |s - t| := by
        have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)
        have h3 : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
            Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
        rw [h3, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h2
      have h4 : τ₁ * ‖s₀‖ ≤ R₀ := by nlinarith only [hτ11, hτ10, hs₀R, hs₀1]
      rw [mul_comm]; gcongr) (fun t _ => harc t) hm0 (by
      have := Real.pi_le_four; nlinarith only [hm1, this, hR0])
  have e1 : Θ (Complex.exp ((Real.pi : ℝ) * Complex.I) * ((τ₁ : ℂ) * (e * s₀))) = Θ ((τ₁ : ℂ) * -(e * s₀)) := by
    rw [Complex.exp_pi_mul_I]; ring_nf
  have e2 : Θ (Complex.exp ((0 : ℝ) * Complex.I) * ((τ₁ : ℂ) * (e * s₀))) = Θ ((τ₁ : ℂ) * (e * s₀)) := by simp
  simp only [e1, e2, Complex.ofReal_one, one_mul] at p1 p2 p3
  -- the ends
  have hclose : ‖e * s₀ - s₀‖ ≤ r₁ / (32 * R₀) := by
    refine le_trans ?_ hηR2
    rw [← sub_one_mul, norm_mul]
    have h1 := heη (η / 2) (by positivity)
    calc _ ≤ η / 2 * R₀ := by gcongr
      _ ≤ _ := by nlinarith only [hη0, hR0]
  have hneq : e * s₀ ≠ s₀ := by
    intro h1
    have h2 := hray 1 (by linarith)
    have h3 : xs + ((1 : ℝ) : ℂ) * Complex.exp (η * Complex.I) * -xs = 0 := by
      rw [← he2]
      have : (e * s₀) ^ 2 = s₀ ^ 2 := by rw [h1]
      rw [mul_pow, hs₀] at this
      push_cast; linear_combination this
    rw [h3] at h2
    exact (hLB 0 (by rw [norm_zero]; exact hR0.le) fun z hz' => by linarith [h2 z hz']).1 iu hJ00
  have k1 := key2 s₀ hs₀ 1 (Or.inl ⟨hs₀b, rfl⟩) _ hclose hneq
  have k2 := key2 (-s₀) (by rw [neg_sq, hs₀]) 0 (Or.inr ⟨hs₀b', rfl⟩) (-(e * s₀))
    (by rw [show -(e * s₀) - -s₀ = -(e * s₀ - s₀) by ring, norm_neg]; exact hclose) (fun h1 => hneq (neg_injective h1))
  have hfin : ‖(1 : ℂ)‖ ≤ (3 * m + 2) * (ρ / (100 * R₀)) := by
    have h1 : (1 : ℂ) = (Θ (e * s₀) - Θ ((τ₁ : ℂ) * (e * s₀))) - (Θ ((τ₁ : ℂ) * -(e * s₀)) - Θ ((τ₁ : ℂ) * (e * s₀))) -
        (Θ (-(e * s₀)) - Θ ((τ₁ : ℂ) * -(e * s₀))) - (Θ (e * s₀) - 1) + (Θ (-(e * s₀)) - 0) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    linarith only [p1, p2, p3, k1, k2]
  rw [norm_one] at hfin
  have h9 : (3 * m + 2) * (ρ / (100 * R₀)) = (3 * (m * ρ) + 2 * ρ) / (100 * R₀) := by field_simp
  rw [h9, le_div_iff₀ (by positivity)] at hfin
  linarith

end

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

omit [Fintype ι] in
theorem Marks.chain_off (h : Marks c σ β a b) {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (hJ : Chain c J n r) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) r) (h0 : ∀ i, J 0 s ≠ b i) : ∀ j ≤ n, ∀ i, J j s ≠ b i := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj i e
    refine ih (by omega) (σ i) ?_
    rw [h.step, ← e, hJ.step j (by omega) s hs]

/-- **Every mark in the domain goes to a mark**, if little mass is lost and the differential is not
small away from few points. -/
theorem Marks.mark_to_mark (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) (h0 : ∑ i, a i = 0) {L : ℝ}
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {J : ℕ → ℂ → ℂ} {n : ℕ} {r R₀ r₁ μ η₁ T₀ δ ρ : ℝ} {u S : ℂ} {N : ℕ} {B : Finset ℂ}
    (hJ : Chain c J n r) (hJ0 : J 0 = fun x => u + S * x) (hS : S ≠ 0) (hu : ∃ i, u = b i) (hJb : ∃ i, J n 0 = b i)
    {y : ℂ} (hy : ∃ i, J 0 y = b i) (hy1 : 1 ≤ ‖y‖) (hyr : ‖y‖ + 1 ≤ r) (hr : r ≤ R₀) (hB : B.card ≤ N)
    (hz : Sizes N (r₁ / 2) R₀ r₁ T₀ η₁ δ ρ) (hμ : 0 < μ)
    (hLB : ∀ x : ℂ, ‖x‖ ≤ R₀ → (∀ z ∈ B, δ ≤ ‖x - z‖) → (∀ i, J 0 x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) x‖)
    (hL0 : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ r₁ → (∀ i, J 0 x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) x‖)
    (hL1 : ∀ x : ℂ, x ≠ y → ‖x - y‖ ≤ r₁ → (∀ i, J 0 x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) x‖)
    (hsmall : (n : ℝ) * L ≤ T₀ ^ 2 * μ * ((ρ / (400 * R₀)) ^ 2 * (Real.pi * (ρ / 2) ^ 2))) : ∃ i, J n y = b i := by
  by_contra hcon
  push Not at hcon
  have hR1 := hz.R1
  have hR0 : 0 < R₀ := by linarith
  have hρ0 := hz.ρ0
  have hr1 := hz.r0
  have hr11 := hz.r1
  have hT0 := hz.T0
  have hδ0 := hz.δ0
  have hT4 := hz.T4
  have hδT := hz.δT
  have hρ8 := hz.ρ8
  have hTR := hz.TR
  have hrpos : 0 < r := by linarith
  have hyR : ‖y‖ ≤ R₀ := by linarith
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hrpos
  have hyrb : y ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
  have hJ0d : ∀ x, HasDerivAt (J 0) S x := by
    intro x; rw [hJ0]
    have := ((hasDerivAt_id x).const_mul S).const_add u
    simpa using this
  have hJ0inj : InjOn (J 0) (ball 0 r) := by
    intro x _ y _ e
    rw [hJ0] at e
    exact mul_left_cancel₀ hS (add_left_cancel e)
  have hdne := hJ.deriv_ne (fun x _ => by rw [(hJ0d x).deriv]; exact hS)
  have hinj := hJ.injOn hJ0inj
  have han : ∀ j ≤ n, ∀ x ∈ ball (0 : ℂ) r, AnalyticAt ℂ (J j) x := fun j hj x hx =>
    (hJ.diff j hj).analyticOnNhd isOpen_ball x hx
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (ρ / (400 * R₀)) ^ 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hρ1 : ρ ≤ 1 := by linarith
  have hsqrt : 4 * √ε = ρ / (100 * R₀) := by
    rw [hε, Real.sqrt_sq (by positivity)]; field_simp; norm_num
  have hε2 : ε ≤ 2 := by
    have h1 : ρ / (400 * R₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ ρ / (400 * R₀) := by positivity
    rw [hε]; nlinarith only [h1, h2]
  rw [← hε] at hsmall
  have hT01 : T₀ ^ 2 ≤ 1 := by nlinarith only [hT0, hT4, hr11, hr1]
  have hpi := Real.pi_pos
  have hsmall' : ∀ ρ' : ℝ, ρ ≤ ρ' → (n : ℝ) * L ≤ μ * (ε * (Real.pi * (ρ' / 2) ^ 2)) := by
    intro ρ' hρ'
    refine hsmall.trans ?_
    calc _ ≤ 1 * μ * (ε * (Real.pi * (ρ / 2) ^ 2)) := by gcongr
      _ = μ * (ε * (Real.pi * (ρ / 2) ^ 2)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℂ → ℂ, Θ = fun s => pull (diff β a b) (J n) s / pull (diff β a b) (J 0) s := ⟨_, rfl⟩
  have key1 : ∀ p : ℂ, ‖p‖ + 1 / 2 ≤ r → (∀ z ∈ B, 2 * δ ≤ ‖p - z‖) →
      ∀ s, ‖s - p‖ ≤ ρ / 4 → ‖Θ s - Θ p‖ ≤ ρ / (100 * R₀) := by
    intro p hpr hpB
    have hin : ∀ s ∈ ball p (2 * ρ), s ∈ ball (0 : ℂ) r := fun s hs => by
      rw [mem_ball_iff_norm] at hs
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le s p]
    have hb : ∀ s ∈ ball p (2 * ρ), (∀ i, J 0 s ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) s‖ := by
      intro s hs
      refine hLB _ ((mem_ball_zero_iff.1 (hin s hs)).le.trans hr) fun z hz' => ?_
      rw [mem_ball_iff_norm] at hs
      have h2 := hpB z hz'
      have h3 := norm_sub_norm_le (p - z) (s - z)
      rw [show p - z - (s - z) = -(s - p) by ring, norm_neg] at h3
      linarith
    have hpp := mem_ball_self (x := p) (by linarith : 0 < 2 * ρ)
    have hne : pull (diff β a b) (J 0) p ≠ 0 := fun e => by
      have := (hb p hpp).2; rw [e, norm_zero] at this; linarith
    have hd : ∀ j ≤ n, DifferentiableAt ℂ (pull (diff β a b) (J j)) p := fun j hj =>
      (((han j hj p (hin p hpp)).deriv.pow 2).mul (AnalyticAt.comp_of_eq (g := diff β a b)
        (analyticOnNhd_diff (J j p) (by
          rintro ⟨i, e⟩; exact h.chain_off hJ (hin p hpp) (hb p hpp).1 j hj i e.symm))
          (han j hj p (hin p hpp)) rfl)).differentiableAt
    have hsub := closedBall_subset_ball (x := p) (by linarith : ρ < 2 * ρ)
    have h4 := h.ratio_chain h0 hL hρ0 (by linarith : ρ < 2 * ρ) (fun j hj => (hJ.diff j hj).mono hin)
      (fun j hj s hs => hJ.step j hj s (hin s hs)) (fun j hj => (hinj j hj).mono fun s hs => hin s (hsub hs))
      (fun s hs _ => (hb s hs).1) hμ (fun s hs _ => (hb s hs).2) hεpos hε2 (hsmall' ρ le_rfl)
      (v := pull (diff β a b) (J n) p / pull (diff β a b) (J 0) p)
      (by rw [Function.update_eq_self]; exact (hd n le_rfl).div (hd 0 (by omega)) hne)
    intro s hs
    rcases eq_or_ne s p with rfl | hsp
    · rw [sub_self, norm_zero]; positivity
    · rw [hΘ, ← hsqrt]; exact h4 s hs hsp
  have key2 : ∀ p : ℂ, ‖p‖ + 1 ≤ r → (∃ i, J 0 p = b i) →
      (∀ x : ℂ, x ≠ p → ‖x - p‖ ≤ r₁ → (∀ i, J 0 x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (J 0) x‖) → ∀ v : ℂ,
      ((∃ j, J n p = b j) ∧ v = 1 ∨ (∀ j, J n p ≠ b j) ∧ v = 0) →
      ∀ s, ‖s - p‖ ≤ r₁ / 8 → s ≠ p → ‖Θ s - v‖ ≤ ρ / (100 * R₀) := by
    rintro p hpr ⟨i, hi⟩ hb v hv
    have hin : ∀ s ∈ ball p r₁, s ∈ ball (0 : ℂ) r := fun s hs => by
      rw [mem_ball_iff_norm] at hs
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le s p]
    have hpp := hin p (mem_ball_self hr1)
    have hpole := h.ratio_at_pole hβ (han 0 (by omega) p hpp) (han n le_rfl p hpp) hi (hdne 0 (by omega) p hpp)
    have hv' : DifferentiableAt ℂ (Function.update
        (fun s => pull (diff β a b) (J n) s / pull (diff β a b) (J 0) s) p v) p := by
      rcases hv with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact hpole.1 h1 (hdne n le_rfl p hpp)
      · exact hpole.2 h1
    have hsub := closedBall_subset_ball (x := p) (by linarith : r₁ / 2 < r₁)
    have h4 := h.ratio_chain h0 hL (by linarith : 0 < r₁ / 2) (by linarith : r₁ / 2 < r₁)
      (fun j hj => (hJ.diff j hj).mono hin)
      (fun j hj s hs => hJ.step j hj s (hin s hs)) (fun j hj => (hinj j hj).mono fun s hs => hin s (hsub hs))
      (fun s hs hsp => (hb s hsp (mem_ball_iff_norm.1 hs).le).1) hμ
      (fun s hs hsp => (hb s hsp (mem_ball_iff_norm.1 hs).le).2) hεpos hε2 (hsmall' _ (by linarith)) hv'
    intro s hs hsp
    rw [hΘ, ← hsqrt]
    exact h4 s (by linarith) hsp
  -- the direction
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨η, hη0, hηN, hray⟩ := exists_ray B hB (w := 0) (V := y) hy1 hT0 hz.η0
    (by have h1 := hz.ηN; have h2 := hz.η0; linarith [add_mul (N : ℝ) 1 η₁]) (δ := δ) hz.δη.le
  have hηR : η * R₀ ≤ r₁ / 8 := by
    have h1 : η * R₀ ≤ (N + 1) * η₁ * R₀ := by have := hz.η0; gcongr; linarith
    have h2 := hz.ηN1
    nlinarith only [h1, h2, hr1, hr11]
  set e := Complex.exp (η * Complex.I) with he
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [zero_add] at hray
  have hrad : ∀ τ ∈ Icc T₀ 1, ∀ s, ‖s - (τ : ℂ) * (e * y)‖ ≤ ρ / 4 →
      ‖Θ s - Θ ((τ : ℂ) * (e * y))‖ ≤ ρ / (100 * R₀) := by
    intro τ hτ
    refine key1 _ ?_ fun z hz' => ?_
    · rw [norm_mul, norm_mul, hen, Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ.1])]
      have h1 : τ * (1 * ‖y‖) ≤ 1 * (1 * ‖y‖) := by have := hτ.2; gcongr
      linarith
    · rw [← mul_assoc]; exact hray τ hτ.1 z hz'
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℕ, 0 < m ∧ 16 * R₀ ≤ m * ρ ∧ m * ρ ≤ 17 * R₀ := by
    refine ⟨⌈16 * R₀ / ρ⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
    · have := Nat.le_ceil (16 * R₀ / ρ)
      rwa [div_le_iff₀ hρ0] at this
    · have := Nat.ceil_lt_add_one (a := 16 * R₀ / ρ) (by positivity)
      have h2 : (16 * R₀ / ρ + 1) * ρ = 16 * R₀ + ρ := by field_simp
      nlinarith only [this, h2, hρ0, hρ1, hR1]
  have hT01' : T₀ ≤ 1 := by linarith
  have p1 := along_path (γ := fun τ => (τ : ℂ) * (e * y)) (K := R₀) hT01' (fun s _ t _ => by
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, norm_mul, hen, one_mul, mul_comm,
        Real.norm_eq_abs]
      gcongr) hrad hm0 (by nlinarith only [hm1, hT0, hR0])
  simp only [Complex.ofReal_one, one_mul] at p1
  have k1 := key2 0 (by rw [norm_zero]; linarith) (by obtain ⟨i, hi⟩ := hu; exact ⟨i, by rw [hJ0]; simp [hi]⟩)
    (fun x hx hx1 => hL0 x hx (by rwa [sub_zero] at hx1)) 1 (Or.inl ⟨hJb, rfl⟩) ((T₀ : ℂ) * (e * y)) (by
      rw [sub_zero, norm_mul, norm_mul, hen, one_mul, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      calc T₀ * ‖y‖ ≤ T₀ * R₀ := by gcongr
        _ ≤ _ := by linarith) (by
      refine mul_ne_zero (by exact_mod_cast hT0.ne') (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      rintro rfl; rw [norm_zero] at hy1; linarith)
  have hclose : ‖e * y - y‖ ≤ r₁ / 8 := by
    rw [← sub_one_mul, norm_mul]
    have h1 : ‖e - 1‖ ≤ η := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := η)
      rw [he, mul_comm]; simpa [abs_of_nonneg hη0] using this
    calc _ ≤ η * R₀ := by gcongr
      _ ≤ _ := hηR
  have hneq : e * y ≠ y := by
    intro h1
    have h2 := hray 1 hT01'
    rw [Complex.ofReal_one, one_mul, h1] at h2
    obtain ⟨i, hi⟩ := hy
    exact (hLB y hyR fun z hz' => by linarith [h2 z hz']).1 i hi
  have k2 := key2 y hyr hy hL1 0 (Or.inr ⟨hcon, rfl⟩) (e * y) hclose hneq
  have hfin : ‖(1 : ℂ)‖ ≤ (m + 2) * (ρ / (100 * R₀)) := by
    have h1 : (1 : ℂ) = (Θ (e * y) - 0) - (Θ (e * y) - Θ ((T₀ : ℂ) * (e * y))) - (Θ ((T₀ : ℂ) * (e * y)) - 1) := by ring
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    linarith only [p1, k1, k2]
  rw [norm_one] at hfin
  have h9 : (m + 2) * (ρ / (100 * R₀)) = (m * ρ + 2 * ρ) / (100 * R₀) := by field_simp
  rw [h9, le_div_iff₀ (by positivity)] at hfin
  linarith

end

/-- Two points at distance at least one lie in different cells of size one half. -/
theorem cell_inj {z w : ℂ} (h1 : ⌊2 * z.re⌋ = ⌊2 * w.re⌋) (h2 : ⌊2 * z.im⌋ = ⌊2 * w.im⌋) : ‖z - w‖ < 1 := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  have b1 : |(z - w).re| < 1 / 2 := by
    rw [Complex.sub_re, abs_lt]; rw [abs_lt] at a1; constructor <;> linarith
  have b2 : |(z - w).im| < 1 / 2 := by
    rw [Complex.sub_im, abs_lt]; rw [abs_lt] at a2; constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- Few separated points lie in a disc. -/
theorem card_le_of_sep (D : ℝ) : ∃ K : ℕ, ∀ (ι : Type) (ξ : ι → ℂ), (∀ i j, i ≠ j → 1 ≤ ‖ξ i - ξ j‖) →
    ∀ s : Finset ι, (∀ i ∈ s, ‖ξ i‖ ≤ D) → s.card ≤ K := by
  classical
  set n : ℤ := ⌈2 * D⌉ + 1 with hn
  refine ⟨((Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n)).card, fun ι ξ hξ s hs => ?_⟩
  refine Finset.card_le_card_of_injOn (fun i => (⌊2 * (ξ i).re⌋, ⌊2 * (ξ i).im⌋)) (fun i hi => ?_)
    fun i _ j _ e => ?_
  · have key : ∀ t : ℝ, |t| ≤ D → ⌊2 * t⌋ ∈ Finset.Icc (-n) n := by
      intro t ht
      rw [abs_le] at ht
      have h1 := Int.le_ceil (2 * D)
      have h2 := Int.floor_le (2 * t)
      have h3 := Int.lt_floor_add_one (2 * t)
      rw [Finset.mem_Icc]
      constructor
      · have : ((-n : ℤ) : ℝ) < ⌊2 * t⌋ + 1 := by rw [hn]; push_cast; linarith
        have : -n < ⌊2 * t⌋ + 1 := by exact_mod_cast this
        omega
      · have : ((⌊2 * t⌋ : ℤ) : ℝ) ≤ n := by rw [hn]; push_cast; linarith
        exact_mod_cast this
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨key _ ((Complex.abs_re_le_norm _).trans (hs i hi)), key _ ((Complex.abs_im_le_norm _).trans (hs i hi))⟩
  · by_contra hne
    simp only [Prod.mk.injEq] at e
    exact absurd (hξ i j hne) (not_le.2 (cell_inj e.1 e.2))

/-- The sum of the inverse cubes of separated points is bounded. -/
theorem sum_cube_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) (ξ : ι → ℂ), (∀ i j, i ≠ j → 1 ≤ ‖ξ i - ξ j‖) →
    ∀ s : Finset ι, (∀ i ∈ s, 2 ≤ ‖ξ i‖) → ∑ i ∈ s, 1 / ‖ξ i‖ ^ 3 ≤ C := by
  classical
  have hsum := EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)
  have h0 : ∀ v : Fin 2 → ℤ, 0 ≤ ‖v‖ ^ (-3 : ℝ) := fun v => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨27 * ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-3 : ℝ), mul_nonneg (by norm_num) (tsum_nonneg h0), fun ι ξ hξ s hs => ?_⟩
  set v : ι → Fin 2 → ℤ := fun i => ![⌊2 * (ξ i).re⌋, ⌊2 * (ξ i).im⌋] with hv
  have hinj : InjOn v s := by
    intro i _ j _ e
    by_contra hne
    have e1 := congrFun e 0
    have e2 := congrFun e 1
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
    exact absurd (hξ i j hne) (not_le.2 (cell_inj e1 e2))
  have hterm : ∀ i ∈ s, 1 / ‖ξ i‖ ^ 3 ≤ 27 * ‖v i‖ ^ (-3 : ℝ) := by
    intro i hi
    have h2 := hs i hi
    have hfl : ∀ t : ℝ, |t| ≤ ‖ξ i‖ → |((⌊2 * t⌋ : ℤ) : ℝ)| ≤ 3 * ‖ξ i‖ ∧ 2 * |t| - 1 ≤ |((⌊2 * t⌋ : ℤ) : ℝ)| := by
      intro t ht
      have h3 := Int.floor_le (2 * t)
      have h4 := Int.lt_floor_add_one (2 * t)
      have h5 : |(⌊2 * t⌋ : ℝ) - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h6 := abs_sub_abs_le_abs_sub (⌊2 * t⌋ : ℝ) (2 * t)
      have h7 := abs_sub_abs_le_abs_sub (2 * t) (⌊2 * t⌋ : ℝ)
      rw [abs_sub_comm] at h7
      rw [abs_mul, abs_two] at h6 h7
      constructor <;> linarith
    have hre := hfl _ (Complex.abs_re_le_norm (ξ i))
    have him := hfl _ (Complex.abs_im_le_norm (ξ i))
    have hle : ‖v i‖ ≤ 3 * ‖ξ i‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k; fin_cases k
      · simpa [hv, Int.norm_eq_abs] using hre.1
      · simpa [hv, Int.norm_eq_abs] using him.1
    have hpos : 0 < ‖v i‖ := by
      have h8 := Complex.norm_le_abs_re_add_abs_im (ξ i)
      rcases le_total |(ξ i).re| |(ξ i).im| with h | h
      · have h9 : |((⌊2 * (ξ i).im⌋ : ℤ) : ℝ)| ≤ ‖v i‖ := by
          simpa [hv, Int.norm_eq_abs] using norm_le_pi_norm (v i) 1
        linarith [him.2]
      · have h9 : |((⌊2 * (ξ i).re⌋ : ℤ) : ℝ)| ≤ ‖v i‖ := by
          simpa [hv, Int.norm_eq_abs] using norm_le_pi_norm (v i) 0
        linarith [hre.2]
    rw [Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ hpos.le hle 3
    nlinarith
  calc _ ≤ ∑ i ∈ s, 27 * ‖v i‖ ^ (-3 : ℝ) := Finset.sum_le_sum hterm
    _ = 27 * ∑ w ∈ s.image v, ‖w‖ ^ (-3 : ℝ) := by rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ _ := by gcongr; exact hsum.sum_le_tsum _ fun w _ => h0 w

/-- The part of the differential that comes from far marks is affine up to a bounded term. -/
theorem far_part {R A : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) (ξ α : ι → ℂ),
    (∀ i j, i ≠ j → 1 ≤ ‖ξ i - ξ j‖) → (∀ i, ‖α i‖ ≤ A) → ∀ s : Finset ι, (∀ i ∈ s, 20 * R ≤ ‖ξ i‖) →
    ∃ e₀ e₁ : ℂ, ‖e₀‖ ≤ s.card * (1 + A) ∧ ‖e₁‖ ≤ s.card * (1 + A) ∧ ∀ x : ℂ, ‖x‖ ≤ 9 * R →
      ‖∑ i ∈ s, (1 / (x - ξ i) ^ 2 + α i / (x - ξ i)) - (e₀ + e₁ * x)‖ ≤ C := by
  obtain ⟨C, hC, hC1⟩ := sum_cube_le
  refine ⟨(100 * R + 200 * A * R ^ 2) * C, by positivity, fun ι ξ α hξ hα s hs => ?_⟩
  have hbig : ∀ i ∈ s, 20 ≤ ‖ξ i‖ := fun i hi => by linarith [hs i hi]
  have hne : ∀ i ∈ s, ξ i ≠ 0 := fun i hi e => by have := hbig i hi; rw [e, norm_zero] at this; linarith
  refine ⟨∑ i ∈ s, (1 / ξ i ^ 2 - α i / ξ i), ∑ i ∈ s, -(α i / ξ i ^ 2), ?_, ?_, fun x hx => ?_⟩
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun i hi => ?_) |> (norm_sum_le _ _).trans
    have h1 := hbig i hi
    have h2 := hα i
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_one, norm_pow, div_le_one (by positivity)]; nlinarith
    · rw [norm_div, div_le_iff₀ (by positivity)]; nlinarith
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun i hi => ?_) |> (norm_sum_le _ _).trans
    have h1 := hbig i hi
    have h2 := hα i
    rw [norm_neg, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ ‖ξ i‖ ^ 2 := by nlinarith
    nlinarith
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ s, ‖1 / (x - ξ i) ^ 2 + α i / (x - ξ i) - (1 / ξ i ^ 2 - α i / ξ i + -(α i / ξ i ^ 2) * x)‖ ≤
        (100 * R + 200 * A * R ^ 2) * (1 / ‖ξ i‖ ^ 3) := by
      intro i hi
      have h1 := hs i hi
      have h2 := hα i
      have h0 := hne i hi
      have hn : 0 < ‖ξ i‖ := norm_pos_iff.2 h0
      have h3 : ‖ξ i‖ / 2 ≤ ‖x - ξ i‖ := by
        have := norm_sub_norm_le (ξ i) x
        rw [norm_sub_rev] at this; linarith
      have h4 : x - ξ i ≠ 0 := by rw [← norm_pos_iff]; linarith
      have e : 1 / (x - ξ i) ^ 2 + α i / (x - ξ i) - (1 / ξ i ^ 2 - α i / ξ i + -(α i / ξ i ^ 2) * x) =
          x * (2 * ξ i - x) / ((x - ξ i) ^ 2 * ξ i ^ 2) + α i * x ^ 2 / (ξ i ^ 2 * (x - ξ i)) := by
        field_simp; ring
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
        have h5 : ‖2 * ξ i - x‖ ≤ 5 / 2 * ‖ξ i‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_two]; linarith
        have h6 : (‖ξ i‖ / 2) ^ 2 * ‖ξ i‖ ^ 2 ≤ ‖x - ξ i‖ ^ 2 * ‖ξ i‖ ^ 2 := by gcongr
        calc ‖x‖ * ‖2 * ξ i - x‖ ≤ 9 * R * (5 / 2 * ‖ξ i‖) := by gcongr
          _ ≤ 25 * R * ‖ξ i‖ := by nlinarith
          _ = 100 * R * (1 / ‖ξ i‖ ^ 3) * ((‖ξ i‖ / 2) ^ 2 * ‖ξ i‖ ^ 2) := by field_simp; ring
          _ ≤ _ := by gcongr
      · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
        have h6 : ‖ξ i‖ ^ 2 * (‖ξ i‖ / 2) ≤ ‖ξ i‖ ^ 2 * ‖x - ξ i‖ := by gcongr
        calc ‖α i‖ * ‖x‖ ^ 2 ≤ A * (9 * R) ^ 2 := by gcongr
          _ ≤ 200 * A * R ^ 2 * (1 / 2) := by nlinarith [mul_nonneg hA (sq_nonneg R)]
          _ = 200 * A * R ^ 2 * (1 / ‖ξ i‖ ^ 3) * (‖ξ i‖ ^ 2 * (‖ξ i‖ / 2)) := by field_simp
          _ ≤ _ := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    exact hC1 ι ξ hξ s fun i hi => by linarith [hbig i hi]

theorem base_point {e₀ e₁ : ℂ} {W : ℝ} (hW : W ≤ max ‖e₀‖ ‖e₁‖) : ∃ p : ℂ, ‖p‖ = 3 / 8 ∧ 3 / 8 * W ≤ ‖e₀ + e₁ * p‖ := by
  have n1 : ‖((3 / 8 : ℝ) : ℂ)‖ = 3 / 8 := by rw [Complex.norm_real]; norm_num
  have h4 : ∀ q : ℂ, ‖q‖ = 3 / 8 → 2 * ‖e₀‖ ≤ ‖e₀ + e₁ * q‖ + ‖e₀ + e₁ * -q‖ ∧
      2 * (‖e₁‖ * (3 / 8)) ≤ ‖e₀ + e₁ * q‖ + ‖e₀ + e₁ * -q‖ := by
    intro q hq
    constructor
    · have := norm_add_le (e₀ + e₁ * q) (e₀ + e₁ * -q)
      rwa [show e₀ + e₁ * q + (e₀ + e₁ * -q) = 2 * e₀ by ring, norm_mul, Complex.norm_two] at this
    · have := norm_sub_le (e₀ + e₁ * q) (e₀ + e₁ * -q)
      rwa [show e₀ + e₁ * q - (e₀ + e₁ * -q) = 2 * (e₁ * q) by ring, norm_mul, Complex.norm_two,
        norm_mul, hq] at this
  obtain ⟨h5, h6⟩ := h4 _ n1
  have h7 : 2 * (3 / 8 * W) ≤ ‖e₀ + e₁ * ((3 / 8 : ℝ) : ℂ)‖ + ‖e₀ + e₁ * -((3 / 8 : ℝ) : ℂ)‖ := by
    rcases le_max_iff.1 hW with h8 | h8
    · linarith [norm_nonneg e₀]
    · linarith
  by_cases h9 : 3 / 8 * W ≤ ‖e₀ + e₁ * ((3 / 8 : ℝ) : ℂ)‖
  · exact ⟨_, n1, h9⟩
  · exact ⟨-((3 / 8 : ℝ) : ℂ), by rw [norm_neg, n1], by push Not at h9; linarith⟩

/-- The differential, multiplied by the squares of the distances to the near marks. -/
theorem near_marks {R A : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) : ∃ (P₀ C₂ C₃ : ℝ) (K : ℕ), 1 ≤ P₀ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
    ∀ (ι : Type) [Fintype ι] (ξ α : ι → ℂ), (∀ i j, i ≠ j → 1 ≤ ‖ξ i - ξ j‖) → (∀ i, ‖α i‖ ≤ A) →
    ∀ i₀, ξ i₀ = 0 → ∃ (L : Finset ι) (F : ℂ → ℂ) (W : ℝ), L.card ≤ K ∧ (∀ i, i ∈ L ↔ ‖ξ i‖ < 20 * R) ∧
      1 ≤ W ∧ W ≤ (1 + A) * Fintype.card ι ∧ DifferentiableOn ℂ F (ball 0 (10 * R)) ∧
      (∀ x : ℂ, ‖x‖ ≤ 9 * R → ‖F x‖ ≤ C₂ * W) ∧ (∀ l ∈ L, 1 ≤ ‖F (ξ l)‖) ∧
      (∀ x : ℂ, ‖x‖ ≤ 9 * R → (∀ i, x ≠ ξ i) → ‖F x‖ ≤ P₀ * ‖diff (fun _ => 1) α ξ x‖) ∧
      ∃ p : ℂ, ‖p‖ ≤ 3 / 8 ∧ W ≤ C₃ * ‖F p‖ := by
  classical
  obtain ⟨C₁, hC₁, hfar⟩ := far_part hR hA
  obtain ⟨K, hK⟩ := card_le_of_sep (20 * R)
  set D : ℝ := 30 * R with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  set P₀ : ℝ := (D ^ 2) ^ K with hP₀
  have hP₀1 : 1 ≤ P₀ := one_le_pow₀ (by nlinarith)
  set C₂ : ℝ := P₀ * (K * (1 + A * D) + (1 + 9 * R) + C₁) with hC₂
  set Q₁ : ℝ := K * (16 + 4 * A) + C₁ with hQ₁
  have hQ₁0 : 0 ≤ Q₁ := by positivity
  set C₃ : ℝ := (8 * Q₁ + 2) + 4 * 16 ^ K with hC₃
  have hC₂1 : 1 ≤ C₂ := by
    rw [hC₂]
    have : 1 ≤ K * (1 + A * D) + (1 + 9 * R) + C₁ := by
      have : 0 ≤ K * (1 + A * D) := by positivity
      linarith
    nlinarith
  have hC₃1 : 1 ≤ C₃ := by rw [hC₃]; have : (0 : ℝ) ≤ 4 * 16 ^ K := by positivity
                           linarith
  refine ⟨P₀, C₂, C₃, K, hP₀1, hC₂1, hC₃1, ?_⟩
  intro ι _ ξ α hξ hα i₀ hi₀
  set L : Finset ι := Finset.univ.filter fun i => ‖ξ i‖ < 20 * R with hL
  have hmemL : ∀ i, i ∈ L ↔ ‖ξ i‖ < 20 * R := fun i => by simp [hL]
  have hLK : L.card ≤ K := hK ι ξ hξ L fun i hi => ((hmemL i).1 hi).le
  obtain ⟨e₀, e₁, he₀, he₁, hE⟩ := hfar ι ξ α hξ hα Lᶜ fun i hi => by
    rw [Finset.mem_compl, hmemL, not_lt] at hi; exact hi
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ → ℂ, E = fun x => ∑ i ∈ Lᶜ, (1 / (x - ξ i) ^ 2 + α i / (x - ξ i)) := ⟨_, rfl⟩
  replace hE : ∀ x : ℂ, ‖x‖ ≤ 9 * R → ‖E x - (e₀ + e₁ * x)‖ ≤ C₁ := by rw [hEdef]; exact hE
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun x => ∑ i ∈ L, (∏ l ∈ L.erase i, (x - ξ l) ^ 2) * (1 + α i * (x - ξ i)) +
    (∏ l ∈ L, (x - ξ l) ^ 2) * E x := ⟨_, rfl⟩
  have hFdiff : ∀ x, (∀ i ∈ L, x ≠ ξ i) → F x = (∏ l ∈ L, (x - ξ l) ^ 2) * diff (fun _ => 1) α ξ x := by
    intro x hx
    have h1 : ∑ i ∈ L, (∏ l ∈ L.erase i, (x - ξ l) ^ 2) * (1 + α i * (x - ξ i)) =
        ∑ i ∈ L, (∏ l ∈ L, (x - ξ l) ^ 2) * (1 / (x - ξ i) ^ 2 + α i / (x - ξ i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.mul_prod_erase L (fun l => (x - ξ l) ^ 2) hi]
      have : x - ξ i ≠ 0 := sub_ne_zero.2 (hx i hi)
      field_simp
    have h2 : diff (fun _ => 1) α ξ x = ∑ i ∈ L, (1 / (x - ξ i) ^ 2 + α i / (x - ξ i)) +
        ∑ i ∈ Lᶜ, (1 / (x - ξ i) ^ 2 + α i / (x - ξ i)) := (Finset.sum_add_sum_compl L _).symm
    simp only [hF, hEdef]
    rw [h1, h2, mul_add, ← Finset.mul_sum]
  have hprodle : ∀ s ⊆ L, ∀ x : ℂ, ‖x‖ ≤ 9 * R → ‖∏ l ∈ s, (x - ξ l) ^ 2‖ ≤ P₀ := by
    intro s hs x hx
    rw [norm_prod]
    calc _ ≤ ∏ _l ∈ s, D ^ 2 := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l hl => ?_
          rw [norm_pow]
          have := (hmemL l).1 (hs hl)
          gcongr
          exact (norm_sub_le _ _).trans (by rw [hD]; linarith)
      _ = (D ^ 2) ^ s.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith) ((Finset.card_le_card hs).trans hLK)
  set W : ℝ := max 1 (max ‖e₀‖ ‖e₁‖) with hW
  have hW1 : 1 ≤ W := le_max_left _ _
  have hWe0 : ‖e₀‖ ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hWe1 : ‖e₁‖ ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hFM : ∀ x : ℂ, ‖x‖ ≤ 9 * R → ‖F x‖ ≤ C₂ * W := by
    intro x hx
    have h1 : ‖∑ i ∈ L, (∏ l ∈ L.erase i, (x - ξ l) ^ 2) * (1 + α i * (x - ξ i))‖ ≤ K * (P₀ * (1 + A * D)) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _i ∈ L, P₀ * (1 + A * D) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [norm_mul]
            refine mul_le_mul (hprodle _ (Finset.erase_subset _ _) x hx) ?_ (norm_nonneg _) (by positivity)
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul]
            have := (hmemL i).1 hi
            have h2 : ‖x - ξ i‖ ≤ D := (norm_sub_le _ _).trans (by rw [hD]; linarith)
            have h3 := hα i
            gcongr
        _ = L.card * (P₀ * (1 + A * D)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by have : (L.card : ℝ) ≤ K := by exact_mod_cast hLK
                    gcongr
    have h2 : ‖E x‖ ≤ W + W * (9 * R) + C₁ := by
      have h3 := hE x hx
      have h4 := norm_add_le (E x - (e₀ + e₁ * x)) (e₀ + e₁ * x)
      rw [sub_add_cancel] at h4
      have h5 : ‖e₀ + e₁ * x‖ ≤ W + W * (9 * R) := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]; gcongr
      linarith
    have h6 : ‖F x‖ ≤ K * (P₀ * (1 + A * D)) + P₀ * (W + W * (9 * R) + C₁) := by
      rw [hF]
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul]; exact mul_le_mul (hprodle L subset_rfl x hx) h2 (norm_nonneg _) (by positivity)
    refine h6.trans ?_
    have h7 : C₂ * W = P₀ * (K * (1 + A * D)) * W + P₀ * (W + W * (9 * R)) + P₀ * C₁ * W := by rw [hC₂]; ring
    have h8 : P₀ * (K * (1 + A * D)) * 1 ≤ P₀ * (K * (1 + A * D)) * W := by gcongr
    have h9 : P₀ * C₁ * 1 ≤ P₀ * C₁ * W := by gcongr
    rw [h7]; linarith
  have hFd : DifferentiableOn ℂ F (ball 0 (10 * R)) := by
    have h1 : DifferentiableOn ℂ E (ball 0 (10 * R)) := by
      intro x hx
      rw [hEdef]
      refine (DifferentiableAt.fun_sum fun i hi => ?_).differentiableWithinAt
      rw [Finset.mem_compl, hmemL, not_lt] at hi
      have : x - ξ i ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl; rw [mem_ball_zero_iff] at hx; linarith
      show DifferentiableAt ℂ (fun x => 1 / (x - ξ i) ^ 2 + α i / (x - ξ i)) x
      have h2 : DifferentiableAt ℂ (fun x => x - ξ i) x := by fun_prop
      have h3 : DifferentiableAt ℂ (fun x => (x - ξ i) ^ 2) x := by fun_prop
      exact ((differentiableAt_const (1 : ℂ)).div h3 (pow_ne_zero 2 this)).add
        ((differentiableAt_const (α i)).div h2 this)
    have hpd : ∀ s : Finset ι, DifferentiableOn ℂ (fun x => ∏ l ∈ s, (x - ξ l) ^ 2) (ball 0 (10 * R)) := fun s =>
      (Differentiable.fun_finsetProd fun l _ => by fun_prop).differentiableOn
    rw [hF]
    refine DifferentiableOn.add (DifferentiableOn.fun_sum fun i _ => (hpd _).mul (by fun_prop)) ((hpd _).mul h1)
  have hFmark : ∀ l ∈ L, 1 ≤ ‖F (ξ l)‖ := by
    intro l hl
    have h1 : F (ξ l) = ∏ m ∈ L.erase l, (ξ l - ξ m) ^ 2 := by
      simp only [hF]
      rw [Finset.prod_eq_zero hl (by simp), zero_mul, add_zero, Finset.sum_eq_single l]
      · simp
      · intro i _ hil
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hil, hl⟩) (by simp), zero_mul]
      · exact fun h => absurd hl h
    rw [h1, norm_prod]
    have h2 : ∏ _m ∈ L.erase l, (1 : ℝ) ≤ ∏ m ∈ L.erase l, ‖(ξ l - ξ m) ^ 2‖ := by
      refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun m hm => ?_
      rw [norm_pow]; exact one_le_pow₀ (hξ l m (Finset.ne_of_mem_erase hm).symm)
    rwa [Finset.prod_const_one] at h2
  have hW0 : 0 < W := by linarith
  have hi₀L : i₀ ∈ L := by rw [hmemL, hi₀, norm_zero]; linarith
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hWc : W ≤ (1 + A) * Fintype.card ι := by
    have h1 : ((Lᶜ).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ _
    have h2 : ((Lᶜ).card : ℝ) * (1 + A) ≤ (1 + A) * Fintype.card ι := by rw [mul_comm]; gcongr
    refine max_le (by nlinarith) (max_le (he₀.trans h2) (he₁.trans h2))
  refine ⟨L, F, W, hLK, hmemL, hW1, hWc, hFd, hFM, hFmark, fun x hx hoff => ?_, ?_⟩
  · rw [hFdiff x fun i _ => hoff i, norm_mul]
    exact mul_le_mul_of_nonneg_right (hprodle L subset_rfl x hx) (norm_nonneg _)
  · -- a base point where the function is not small
    have h16 : (0 : ℝ) < 16 ^ K := by positivity
    rcases le_total W (8 * Q₁ + 2) with h | h
    · refine ⟨0, by rw [norm_zero]; norm_num, ?_⟩
      have h1 := hFmark i₀ hi₀L
      rw [hi₀] at h1
      have h2 : 8 * Q₁ + 2 ≤ C₃ := by rw [hC₃]; linarith
      calc W ≤ C₃ * 1 := by linarith
        _ ≤ _ := by gcongr
    · obtain ⟨p, hp, hpW⟩ := base_point (e₀ := e₀) (e₁ := e₁) (W := W) (by
        rcases max_choice 1 (max ‖e₀‖ ‖e₁‖) with h3 | h3
        · rw [← hW] at h3; linarith
        · rw [← hW] at h3; exact h3.le)
      refine ⟨p, hp.le, ?_⟩
      have hdist : ∀ i ∈ L, 1 / 4 ≤ ‖p - ξ i‖ := by
        intro i _
        by_cases hii : i = i₀
        · rw [hii, hi₀, sub_zero, hp]; norm_num
        · have h1 := hξ i i₀ hii
          rw [hi₀, sub_zero] at h1
          have h2 := norm_sub_norm_le (ξ i) p
          rw [norm_sub_rev] at h2; linarith
      have hoff : ∀ i ∈ L, p ≠ ξ i := fun i hi e => by
        have := hdist i hi; rw [e, sub_self, norm_zero] at this; linarith
      have h1 := hFdiff p hoff
      have hnear : ‖∑ i ∈ L, (1 / (p - ξ i) ^ 2 + α i / (p - ξ i))‖ ≤ K * (16 + 4 * A) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _i ∈ L, (16 + 4 * A) := by
              refine Finset.sum_le_sum fun i hi => (norm_add_le _ _).trans ?_
              have h2 := hdist i hi
              have h3 : 0 < ‖p - ξ i‖ := by linarith
              rw [norm_div, norm_one, norm_div, norm_pow]
              refine add_le_add ?_ ?_
              · rw [div_le_iff₀ (by positivity)]; nlinarith
              · rw [div_le_iff₀ h3]; nlinarith [hα i]
          _ = L.card * (16 + 4 * A) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by have : (L.card : ℝ) ≤ K := by exact_mod_cast hLK
                      gcongr
      have h2 : diff (fun _ => 1) α ξ p = ∑ i ∈ L, (1 / (p - ξ i) ^ 2 + α i / (p - ξ i)) + E p := by
        simp only [diff, hEdef]; rw [Finset.sum_add_sum_compl]
      have h3 := hE p (by rw [hp]; linarith)
      have h4 : 3 / 8 * W - Q₁ ≤ ‖diff (fun _ => 1) α ξ p‖ := by
        have h5 : e₀ + e₁ * p = diff (fun _ => 1) α ξ p - ∑ i ∈ L, (1 / (p - ξ i) ^ 2 + α i / (p - ξ i)) -
            (E p - (e₀ + e₁ * p)) := by rw [h2]; ring
        have h6 := norm_sub_le (diff (fun _ => 1) α ξ p - ∑ i ∈ L, (1 / (p - ξ i) ^ 2 + α i / (p - ξ i)))
          (E p - (e₀ + e₁ * p))
        rw [← h5] at h6
        have h7 := norm_sub_le (diff (fun _ => 1) α ξ p) (∑ i ∈ L, (1 / (p - ξ i) ^ 2 + α i / (p - ξ i)))
        have h8 : ‖E p - (e₀ + e₁ * p)‖ ≤ C₁ := h3
        linarith
      have h5 : W / 4 ≤ ‖diff (fun _ => 1) α ξ p‖ := by linarith
      have h6 : 1 / 16 ^ K ≤ ‖∏ l ∈ L, (p - ξ l) ^ 2‖ := by
        rw [norm_prod]
        calc (1 : ℝ) / 16 ^ K = (1 / 16) ^ K := by rw [one_div, one_div, inv_pow]
          _ ≤ (1 / 16) ^ L.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hLK
          _ = ∏ _l ∈ L, (1 / 16 : ℝ) := by rw [Finset.prod_const]
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) fun l hl => by
              rw [norm_pow]; have := hdist l hl; nlinarith
      have h7 : 1 / 16 ^ K * (W / 4) ≤ ‖F p‖ := by rw [h1, norm_mul]; gcongr
      have h8 : 4 * 16 ^ K ≤ C₃ := by rw [hC₃]; linarith
      calc W = 4 * 16 ^ K * (1 / 16 ^ K * (W / 4)) := by field_simp
        _ ≤ C₃ * ‖F p‖ := by gcongr

/-- **Lower bounds for the differential**, with constants that do not depend on the number of marks,
when the marks are at distance at least one from each other and the simple coefficients are bounded. -/
theorem lower_diff {R A : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] (ξ α : ι → ℂ), (∀ i j, i ≠ j → 1 ≤ ‖ξ i - ξ j‖) → (∀ i, ‖α i‖ ≤ A) →
    ∀ i₀, ξ i₀ = 0 → ∃ B : Finset ℂ, B.card ≤ N ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℂ, ‖x‖ ≤ R → (∀ z ∈ B, δ ≤ ‖x - z‖) →
        (∀ i, x ≠ ξ i) ∧ δ ^ N / C ≤ ‖diff (fun _ => 1) α ξ x‖) ∧
      ∀ l, ‖ξ l‖ ≤ R → ∀ x : ℂ, x ≠ ξ l → ‖x - ξ l‖ ≤ 1 / (C * Fintype.card ι) →
        (∀ i, x ≠ ξ i) ∧ 1 / C ≤ ‖diff (fun _ => 1) α ξ x‖ := by
  classical
  obtain ⟨P₀, C₂, C₃, K, hP₀1, hC₂1, hC₃1, hmain⟩ := near_marks hR hA
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (C₂ * C₃) (by norm_num : (1 : ℝ) < 3 / 2)
  set M : ℝ := C₂ * C₃ with hM
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  set C₄ : ℝ := (8 * R) ^ n₀ * (4 * M ^ 2) * C₃ * P₀ with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  obtain ⟨C, hC1, hC4, hCA, hCP⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₄ ≤ C ∧ 4 * C₂ * (1 + A) ≤ C ∧ 2 * P₀ ≤ C := by
    have h1 : 0 ≤ 4 * C₂ * (1 + A) := by positivity
    exact ⟨1 + C₄ + 4 * C₂ * (1 + A) + 2 * P₀, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨C, n₀ + K, hC1, ?_⟩
  intro ι _ ξ α hξ hα i₀ hi₀
  obtain ⟨L, F, W, hLK, hmemL, hW1, hWc, hFd, hFM, hFmark, hFP, p, hp, hpF⟩ := hmain ι ξ α hξ hα i₀ hi₀
  have hW0 : 0 < W := by linarith
  obtain ⟨B₀, hB₀, hB₀1⟩ := lower_off_zeros (R := 2 * R) (M := M) (by linarith) hn₀ (p := p)
    (F := fun x => ((C₃ / W : ℝ) : ℂ) * F x)
    ((hFd.mono (ball_subset_ball' (by rw [dist_zero_right]; linarith))).const_mul _) (fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [mem_closedBall_iff_norm] at hx
      have h1 := hFM x (by have := norm_sub_norm_le x p; linarith)
      calc _ ≤ C₃ / W * (C₂ * W) := by gcongr
        _ = M := by rw [hM]; field_simp)
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hW0]
        linarith)
  refine ⟨B₀ ∪ L.image ξ, (Finset.card_union_le _ _).trans (add_le_add hB₀ (Finset.card_image_le.trans hLK)),
    fun δ hδ hδ1 x hx hxB => ?_, fun l hl x hxl hx => ?_⟩
  · have hoff : ∀ i, x ≠ ξ i := by
      intro i e
      by_cases hi : i ∈ L
      · have := hxB (ξ i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
        rw [e, sub_self, norm_zero] at this; linarith
      · rw [hmemL, not_lt, ← e] at hi; linarith
    refine ⟨hoff, ?_⟩
    have h1 := hB₀1 x (by have := norm_sub_le x p; linarith) δ hδ (by linarith) fun z hz =>
      hxB z (Finset.mem_union_left _ hz)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    have h2 := hFP x (by linarith) hoff
    have h3 : C₃ / W ≤ C₃ := div_le_self (by linarith) hW1
    have h4 : (δ / (4 * (2 * R))) ^ n₀ * (1 / (4 * M ^ 2)) ≤ C₃ * (P₀ * ‖diff (fun _ => 1) α ξ x‖) :=
      h1.trans (by gcongr)
    have h5 : δ ^ n₀ ≤ C₄ * ‖diff (fun _ => 1) α ξ x‖ := by
      have h6 : (δ / (4 * (2 * R))) ^ n₀ * (1 / (4 * M ^ 2)) = δ ^ n₀ / ((8 * R) ^ n₀ * (4 * M ^ 2)) := by
        rw [div_pow, show 4 * (2 * R) = 8 * R by ring]; field_simp
      rw [h6, div_le_iff₀ (by positivity)] at h4
      rw [hC₄]; linarith
    rw [div_le_iff₀ (by linarith)]
    calc δ ^ (n₀ + K) ≤ δ ^ n₀ := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
      _ ≤ C₄ * ‖diff (fun _ => 1) α ξ x‖ := h5
      _ ≤ _ := by rw [mul_comm]; gcongr
  · have hlL : l ∈ L := by rw [hmemL]; linarith
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
    have hx' : ‖x - ξ l‖ * (4 * C₂ * W) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hx
      have h9 : 4 * C₂ * W ≤ C * Fintype.card ι := by
        calc 4 * C₂ * W ≤ 4 * C₂ * ((1 + A) * Fintype.card ι) := by gcongr
          _ = 4 * C₂ * (1 + A) * Fintype.card ι := by ring
          _ ≤ _ := by gcongr
      exact (mul_le_mul_of_nonneg_left h9 (norm_nonneg _)).trans hx
    have hx1 : ‖x - ξ l‖ < 1 := by
      have : 4 * 1 * 1 ≤ 4 * C₂ * W := by gcongr
      nlinarith [norm_nonneg (x - ξ l)]
    have hoff : ∀ i, x ≠ ξ i := by
      intro i e
      by_cases hil : i = l
      · exact hxl (by rw [e, hil])
      · have := hξ i l hil; rw [← e] at this; linarith
    refine ⟨hoff, ?_⟩
    have hsub : ball (ξ l) 1 ⊆ ball 0 (10 * R) := ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hin : ∀ y ∈ ball (ξ l) 1, ‖y‖ ≤ 9 * R := fun y hy => by
      rw [mem_ball_iff_norm] at hy
      have := norm_sub_norm_le y (ξ l); linarith
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * C₂ * W) (hFd.mono hsub) (fun y hy => by
      rw [mem_closedBall_iff_norm]
      have h2 := hFM y (hin y hy)
      have h3 := hFM (ξ l) (by linarith)
      refine (norm_sub_le _ _).trans ?_; linarith) (mem_ball_iff_norm.2 hx1)
    rw [dist_eq_norm, dist_eq_norm, div_one] at h1
    have h2 : 1 / 2 ≤ ‖F x‖ := by
      have h3 := norm_sub_norm_le (F (ξ l)) (F x)
      rw [norm_sub_rev] at h3
      have h4 := hFmark l hlL
      nlinarith
    have h3 := hFP x (hin x (mem_ball_iff_norm.2 hx1)) hoff
    rw [div_le_iff₀ (by linarith)]
    have h4 : 1 / 2 ≤ P₀ * ‖diff (fun _ => 1) α ξ x‖ := h2.trans h3
    calc (1 : ℝ) ≤ 2 * P₀ * ‖diff (fun _ => 1) α ξ x‖ := by linarith
      _ ≤ _ := by rw [mul_comm]; gcongr

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

theorem Chain.comp {J : ℕ → ℂ → ℂ} {n : ℕ} {r r' : ℝ} (h : Chain c J n r) {κ : ℂ → ℂ}
    (hκ : DifferentiableOn ℂ κ (ball 0 r')) (hm : MapsTo κ (ball 0 r') (ball 0 r)) :
    Chain c (fun j x => J j (κ x)) n r' :=
  ⟨fun j hj => (h.diff j hj).comp hκ hm, fun j hj x hx => h.step j hj (κ x) (hm hx)⟩

theorem Chain.congr {J J' : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r)
    (he : ∀ j ≤ n, EqOn (J' j) (J j) (ball 0 r)) : Chain c J' n r :=
  ⟨fun j hj => (h.diff j hj).congr (he j hj), fun j hj x hx => by
    rw [he (j + 1) hj hx, he j hj.le hx]; exact h.step j hj x hx⟩

/-- One more inverse branch exists if the critical value is not taken. -/
theorem Chain.extend {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (hr : 0 < r) (h : Chain c J n r)
    (hc : ∀ x ∈ ball (0 : ℂ) r, J n x ≠ c) {w : ℂ} (hw : w ^ 2 + c = J n 0) :
    ∃ J' : ℕ → ℂ → ℂ, (∀ j ≤ n, J' j = J j) ∧ J' (n + 1) 0 = w ∧ Chain c J' (n + 1) r := by
  obtain ⟨g, hg, hg1⟩ := exists_sqrt hr ((h.diff n le_rfl).sub_const c) fun x hx => sub_ne_zero.2 (hc x hx)
  obtain ⟨g, hg, hg1, hg0⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, g z ^ 2 = J n z - c) ∧ g 0 = w := by
    have h1 := hg1 0 (mem_ball_self hr)
    rw [← hw, add_sub_cancel_right] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact ⟨g, hg, hg1, h2⟩
    · exact ⟨fun z => -g z, hg.neg, fun z hz => by rw [neg_sq]; exact hg1 z hz, by
        show -g 0 = w; rw [h2, neg_neg]⟩
  refine ⟨fun j => if j ≤ n then J j else g, fun j hj => if_pos hj, ?_, ?_, ?_⟩
  · simp only [if_neg (by omega : ¬ n + 1 ≤ n)]; exact hg0
  · intro j hj
    by_cases hjn : j ≤ n
    · simp only [if_pos hjn]; exact h.diff j hjn
    · simp only [if_neg hjn]; exact hg
  · intro j hj x hx
    rcases Nat.lt_or_ge j n with hjn | hjn
    · simp only [if_pos hjn.le, if_pos (by omega : j + 1 ≤ n)]; exact h.step j hjn x hx
    · obtain rfl : j = n := by omega
      simp only [if_pos le_rfl, if_neg (by omega : ¬ j + 1 ≤ j)]
      rw [hg1 x hx, sub_add_cancel]

/-- Chains with the same start and the same values at the center agree. -/
theorem Chain.unique {J J' : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r) (h' : Chain c J' n r)
    (hr : 0 < r) (hd : ∀ x ∈ ball (0 : ℂ) r, deriv (J 0) x ≠ 0) (h0 : EqOn (J' 0) (J 0) (ball 0 r))
    (hv : ∀ j ≤ n, J' j 0 = J j 0) : ∀ j ≤ n, EqOn (J' j) (J j) (ball 0 r) := by
  have hdJ := h.deriv_ne hd
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hne : ∀ x ∈ ball (0 : ℂ) r, J (j + 1) x ≠ 0 := by
      intro x hx e
      refine hdJ j (by omega) x hx ?_
      have h1 := (((h.diff (j + 1) hj).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.pow 2).add_const c
      have h2 := h1.congr_of_eventuallyEq (f₁ := J j) (by
        filter_upwards [isOpen_ball.mem_nhds hx] with t ht using (h.step j (by omega) t ht).symm)
      rw [h2.deriv, e]; simp
    have hsq : ∀ x ∈ ball (0 : ℂ) r, J' (j + 1) x = J (j + 1) x ∨ J' (j + 1) x = -J (j + 1) x := by
      intro x hx
      have h2 := h.step j (by omega) x hx
      have h3 := h'.step j (by omega) x hx
      rw [h1 hx, ← h2, add_left_inj] at h3
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h3
    have hpre : IsPreconnected (ball (0 : ℂ) r) := (convex_ball 0 r).isPreconnected
    exact hpre.eq_of_sq_eq (h'.diff _ hj).continuousOn (h.diff _ hj).continuousOn (fun x hx => by
      simp only [Pi.pow_apply]
      rcases hsq x hx with h2 | h2 <;> rw [h2]; rw [neg_sq]) (fun {x} hx => hne x hx) (mem_ball_self hr) (hv _ hj)

/-- `r` is a good radius at the mark `i`: the other marks are at distance at least `r`, and the
inverse branches along the cycle exist on the ball of radius `r`. -/
def Good (c : ℂ) (σ : Equiv.Perm ι) (b : ι → ℂ) (P : ℕ) (i : ι) (r : ℝ) : Prop :=
  0 < r ∧ (∀ k, k ≠ i → r ≤ ‖b k - b i‖) ∧ ∃ J : ℕ → ℂ → ℂ, (J 0 = fun x => b i + r * x) ∧ Chain c J P 1 ∧
    ∀ j ≤ P, J j 0 = b ((σ⁻¹ ^ j) i)

omit [Fintype ι] in
theorem Marks.back (h : Marks c σ β a b) (i : ι) (j : ℕ) : b ((σ⁻¹ ^ (j + 1)) i) ^ 2 + c = b ((σ⁻¹ ^ j) i) := by
  rw [← h.step, pow_succ', Equiv.Perm.mul_apply, show σ (σ⁻¹ ((σ⁻¹ ^ j) i)) = (σ⁻¹ ^ j) i from σ.apply_symm_apply _]

omit [Fintype ι] in
theorem Marks.ne_critical (h : Marks c σ β a b) (i : ι) : b i ≠ c := by
  intro e
  have h1 := h.step (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply _, e] at h1
  have h2 : b (σ⁻¹ i) ^ 2 = 0 := by linear_combination -h1
  exact h.ne _ (pow_eq_zero_iff two_ne_zero |>.1 h2)

omit [Fintype ι] in
theorem Good.mono {P : ℕ} {i : ι} {r r' : ℝ} (h : Good c σ b P i r) (h0 : 0 < r') (hr : r' ≤ r) : Good c σ b P i r' := by
  obtain ⟨hr0, h1, J, hJ0, hJ, hJv⟩ := h
  refine ⟨h0, fun k hk => hr.trans (h1 k hk), fun j x => J j ((r' / r : ℝ) * x), ?_, ?_, fun j hj => ?_⟩
  · ext x; show J 0 _ = _; rw [hJ0]; push_cast
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    field_simp
  · refine hJ.comp (by fun_prop) fun x hx => ?_
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : r' / r ≤ 1 := (div_le_one hr0).2 hr
    nlinarith [norm_nonneg x]
  · simp only [mul_zero]; exact hJv j hj

theorem Marks.exists_good (h : Marks c σ β a b) (P : ℕ) (i : ι) : ∃ r, Good c σ b P i r := by
  classical
  have key : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∃ J : ℕ → ℂ → ℂ, (J 0 = fun x => b i + r * x) ∧ Chain c J n 1 ∧
      ∀ j ≤ n, J j 0 = b ((σ⁻¹ ^ j) i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, one_pos, fun _ x => b i + (1 : ℝ) * x, rfl, ⟨fun j _ => by fun_prop, fun j hj => by omega⟩, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      simp
    | succ n ih =>
      obtain ⟨r, hr, J, hJ0, hJ, hJv⟩ := ih
      have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), J n x ≠ c := by
        refine ((hJ.diff n le_rfl).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).eventually_ne ?_
        rw [hJv n le_rfl]; exact h.ne_critical _
      obtain ⟨η, hη, hη1⟩ := Metric.eventually_nhds_iff_ball.1 h1
      set η' := min η 1 with hη'
      have hη0 : 0 < η' := lt_min hη one_pos
      have hm : MapsTo (fun x : ℂ => (η' : ℂ) * x) (ball 0 1) (ball 0 η') := fun x hx => by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]; nlinarith
      have hJ' := hJ.comp (r' := 1) (κ := fun x : ℂ => (η' : ℂ) * x) (by fun_prop)
        fun x hx => ball_subset_ball (min_le_right _ _) (hm hx)
      obtain ⟨J', hJ'1, hJ'2, hJ'3⟩ := hJ'.extend one_pos (fun x hx => hη1 _ (ball_subset_ball (min_le_left _ _) (hm hx)))
        (w := b ((σ⁻¹ ^ (n + 1)) i)) (by simp only [mul_zero]; rw [hJv n le_rfl]; exact h.back i n)
      refine ⟨r * η', by positivity, J', ?_, hJ'3, fun j hj => ?_⟩
      · rw [hJ'1 0 (by omega), hJ0]; ext x; push_cast; ring
      · rcases Nat.lt_or_ge n j with hjn | hjn
        · obtain rfl : j = n + 1 := by omega
          exact hJ'2
        · rw [hJ'1 j hjn]; simp only [mul_zero]; exact hJv j hjn
  obtain ⟨r, hr, J, hJ0, hJ, hJv⟩ := key P
  obtain ⟨r₁, hr₁, hsep⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ k, k ≠ i → r₁ ≤ ‖b k - b i‖ := by
    by_cases hne : (Finset.univ.erase i).Nonempty
    · obtain ⟨k, hk, hk1⟩ := Finset.exists_min_image (Finset.univ.erase i) (fun k => ‖b k - b i‖) hne
      refine ⟨‖b k - b i‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hk (h.inj e)),
        fun l hl => hk1 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)⟩
    · refine ⟨1, one_pos, fun k hk => absurd ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩⟩ hne⟩
  refine ⟨min r r₁, lt_min hr hr₁, fun k hk => (min_le_right _ _).trans (hsep k hk), ?_⟩
  have h0 : 0 < min r r₁ := lt_min hr hr₁
  refine ⟨fun j x => J j ((min r r₁ / r : ℝ) * x), ?_, ?_, fun j hj => ?_⟩
  · ext x; show J 0 _ = _; rw [hJ0]; push_cast
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  · refine hJ.comp (by fun_prop) fun x hx => ?_
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : min r r₁ / r ≤ 1 := (div_le_one hr).2 (min_le_left _ _)
    nlinarith [norm_nonneg x]
  · simp only [mul_zero]; exact hJv j hj

/-- The critical value is never taken before the last level. -/
theorem Chain.ne_critical {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r)
    (hd : ∀ x ∈ ball (0 : ℂ) r, deriv (J 0) x ≠ 0) : ∀ j < n, ∀ x ∈ ball (0 : ℂ) r, J j x ≠ c := by
  intro j hj x hx e
  have h1 := h.step j hj x hx
  have h2 : J (j + 1) x = 0 := by
    have : J (j + 1) x ^ 2 = 0 := by linear_combination h1 + e
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine h.deriv_ne hd j hj.le x hx ?_
  have h3 := (((h.diff (j + 1) hj).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.pow 2).add_const c
  have h4 := h3.congr_of_eventuallyEq (f₁ := J j) (by
    filter_upwards [isOpen_ball.mem_nhds hx] with t ht using (h.step j hj t ht).symm)
  rw [h4.deriv, h2]; simp

omit [Fintype ι] in
theorem Good.le {P : ℕ} (hP : 0 < P) {i : ι} {r : ℝ} (h : Good c σ b P i r) : r ≤ ‖c - b i‖ := by
  obtain ⟨hr0, -, J, hJ0, hJ, -⟩ := h
  by_contra hlt
  push Not at hlt
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine hJ.ne_critical (fun x _ => ?_) 0 hP ((c - b i) / r) ?_ ?_
  · have : HasDerivAt (J 0) r x := by
      rw [hJ0]; simpa using ((hasDerivAt_id x).const_mul (r : ℂ)).const_add (b i)
    rw [this.deriv]; exact hr'
  · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (div_lt_one hr0).2 hlt
  · rw [hJ0]; field_simp; ring

end

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

theorem Chain.orbit_eq {J : ℕ → ℂ → ℂ} {n : ℕ} {r : ℝ} (h : Chain c J n r) {x : ℂ} (hx : x ∈ ball (0 : ℂ) r) :
    ∀ j ≤ n, orbit c j (J j x) = J 0 x := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [RayLanding.orbit_add']
    show orbit c j (J (j + 1) x ^ 2 + c) = _
    rw [h.step j (by omega) x hx]; exact ih (by omega)

/-- Distortion of the inverse branches. -/
theorem Chain.koebe {J : ℕ → ℂ → ℂ} {n : ℕ} {R s : ℝ} {u : ℂ} (hR : 0 < R) (hs : 0 < s) (h : Chain c J n R)
    (hJ0 : J 0 = fun x => u + s * x) {j : ℕ} (hj : j ≤ n) :
    deriv (orbit c j) (J j 0) * deriv (J j) 0 = s ∧
    (∀ ζ : ℂ, ‖ζ - J j 0‖ < R * ‖deriv (J j) 0‖ / 24 → ∃ x ∈ ball (0 : ℂ) R, J j x = ζ) ∧
    (∀ x : ℂ, ‖x‖ < R / 2 → ‖J j x - J j 0 - deriv (J j) 0 * x‖ ≤ 300000 * ‖deriv (J j) 0‖ * ‖x‖ ^ 2 / R) ∧
    ‖deriv (deriv (J j)) 0‖ ≤ 800000 * ‖deriv (J j) 0‖ / R := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hJ0d : ∀ x, HasDerivAt (J 0) s x := by
    intro x; rw [hJ0]; simpa using ((hasDerivAt_id x).const_mul (s : ℂ)).const_add u
  have hne : deriv (J j) 0 ≠ 0 := h.deriv_ne (fun x _ => by rw [(hJ0d x).deriv]; exact hs') j hj 0 h0
  set D := deriv (J j) 0 with hD
  have hdJ : HasDerivAt (J j) D 0 := ((h.diff j hj).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have horb : Differentiable ℂ (orbit c j) := JuliaExterior.differentiable_orbit c j
  set F : ℂ → ℂ := fun w => (J j (R * w) - J j 0) / (R * D) with hF
  set G : ℂ → ℂ := fun v => (orbit c j (J j 0 + R * D * v) - u) / (s * R) with hG
  have hm : MapsTo (fun w : ℂ => (R : ℂ) * w) (ball 0 1) (ball 0 R) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    (((h.diff j hj).comp (by fun_prop) hm).sub_const _).div_const _
  have hGd : Differentiable ℂ G := ((horb.comp (by fun_prop)).sub_const _).div_const _
  have hGF : ∀ w ∈ ball (0 : ℂ) 1, G (F w) = w := by
    intro w hw
    have h1 := h.orbit_eq (hm hw) j hj
    simp only [hF, hG]
    rw [mul_div_cancel₀ _ (mul_ne_zero hR' hne), add_sub_cancel, h1, hJ0]
    field_simp; ring
  have hF0 : F 0 = 0 := by simp [hF]
  have hF1 : HasDerivAt F 1 0 := by
    have h1 : HasDerivAt (fun w : ℂ => (R : ℂ) * w) R 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => J j (R * w)) (D * R) 0 := by
      refine HasDerivAt.comp (0 : ℂ) (h₂ := J j) ?_ h1; rwa [mul_zero]
    refine ((h2.sub_const (J j 0)).div_const (R * D)).congr_deriv ?_
    field_simp
  have hk := weak_koebe hFd hGd hGF hF0 hF1.deriv
  have hk2 := weak_koebe_sub hFd hGd hGF hF0 hF1.deriv
  have hback : ∀ x : ℂ, J j x = J j 0 + R * D * F (x / R) := by
    intro x; simp only [hF]; rw [mul_div_cancel₀ _ hR', mul_div_cancel₀ _ (mul_ne_zero hR' hne)]; ring
  have hDpos : 0 < ‖D‖ := norm_pos_iff.2 hne
  refine ⟨?_, fun ζ hζ => ?_, fun x hx => ?_, ?_⟩
  · have h1 := ((horb (J j 0)).hasDerivAt.comp (0 : ℂ) hdJ)
    exact h1.unique ((hJ0d 0).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx using h.orbit_eq hx j hj))
  · obtain ⟨w, hw, h1⟩ := hk.1 ((ζ - J j 0) / (R * D)) (by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ (by positivity)]; linarith)
    refine ⟨R * w, hm hw, ?_⟩
    rw [hback, mul_div_cancel_left₀ _ hR', h1, mul_div_cancel₀ _ (mul_ne_zero hR' hne)]; ring
  · have h1 := hk2 (x / R) (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ hR]; linarith)
    have h2 : J j x - J j 0 - D * x = R * D * (F (x / R) - x / R) := by
      rw [hback x]; field_simp; ring
    rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc _ ≤ R * ‖D‖ * (300000 * ‖x / R‖ ^ 2) := by gcongr
      _ = _ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; field_simp
  · have hFb : ∀ w ∈ ball (0 : ℂ) (1 / 4), ‖deriv F w‖ ≤ 200000 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      have hsub : closedBall w (1 / 4) ⊆ ball 0 1 := fun z hz => by
        rw [mem_closedBall_iff_norm] at hz; rw [mem_ball_zero_iff]; linarith [norm_sub_norm_le z w]
      have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1 / 4) (C := 50000) (f := F) (by norm_num)
        (DifferentiableOn.diffContOnCl (by rw [closure_ball _ (by norm_num)]; exact hFd.mono hsub))
        fun z hz => hk.2 z (by
          have := mem_sphere_iff_norm.1 hz; linarith [norm_sub_norm_le z w])
      refine this.trans (by norm_num)
    have hFd2 : DifferentiableOn ℂ (deriv F) (ball 0 1) := hFd.deriv isOpen_ball
    have hF2 : ‖deriv (deriv F) 0‖ ≤ 800000 := by
      have key : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), ‖deriv (deriv F) 0‖ ≤ 200000 / x := by
        intro x hx
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hx.1
          (DifferentiableOn.diffContOnCl (by
            rw [closure_ball _ hx.1.ne']; exact hFd2.mono (closedBall_subset_ball (by linarith [hx.2])))) fun z hz =>
              hFb z (by rw [mem_sphere_iff_norm, sub_zero] at hz; rw [mem_ball_zero_iff, hz]; exact hx.2)
      have hlim : Tendsto (fun x : ℝ => 200000 / x) (𝓝[<] (1 / 4)) (𝓝 (200000 / (1 / 4))) :=
        (tendsto_const_nhds.div tendsto_id (by norm_num)).mono_left nhdsWithin_le_nhds
      have := ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx using key x hx)
      refine this.trans (by norm_num)
    have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), deriv (J j) x = D * deriv F (x / R) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      have hx' : x / R ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hx
      have h2 := (hFd.differentiableAt (isOpen_ball.mem_nhds hx')).hasDerivAt.comp x ((hasDerivAt_id x).div_const (R : ℂ))
      have h3 := (h2.const_mul (R * D)).const_add (J j 0)
      have h4 : HasDerivAt (J j) (R * D * (deriv F (x / R) * (1 / R))) x :=
        h3.congr_of_eventuallyEq (Eventually.of_forall fun y => hback y)
      rw [h4.deriv]; field_simp
    have h2 : deriv (deriv (J j)) 0 = D * (deriv (deriv F) 0 * (1 / R)) := by
      rw [(EventuallyEq.deriv_eq h1)]
      have h3 : HasDerivAt (deriv F) (deriv (deriv F) 0) ((0 : ℂ) / R) := by
        rw [zero_div]; exact (hFd2.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      exact ((h3.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).div_const (R : ℂ))).const_mul D).deriv
    rw [h2, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc _ ≤ ‖D‖ * (800000 * (1 / R)) := by gcongr
      _ = _ := by ring

omit [Fintype ι] in
/-- The simple coefficients are bounded by the inverse of a good radius. -/
theorem Marks.coef_le (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) {P : ℕ} {i : ι} {r δ : ℝ} (hg : Good c σ b P i r)
    (hper : (σ⁻¹ ^ P) i = i) (hδ : 0 < δ) (h1 : 1 ≤ ‖deriv (orbit c P) (b i)‖) (h2 : ‖deriv (orbit c P) (b i)‖ ≤ 2)
    (h3 : δ ≤ ‖deriv (orbit c P) (b i) - 1‖) : ‖a i‖ * r ≤ 1600000 / δ := by
  obtain ⟨hr, -, J, hJ0, hJ, hJv⟩ := hg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hJ0d : ∀ x, HasDerivAt (J 0) r x := by
    intro x; rw [hJ0]; simpa using ((hasDerivAt_id x).const_mul (r : ℂ)).const_add (b i)
  have hne := hJ.deriv_ne (fun x _ => by rw [(hJ0d x).deriv]; exact hr')
  have key : ∀ j ≤ P, a ((σ⁻¹ ^ j) i) * deriv (J j) 0 + deriv (deriv (J j)) 0 / deriv (J j) 0 = a i * r := by
    intro j
    induction j with
    | zero =>
      intro _
      have : deriv (J 0) = fun _ => (r : ℂ) := by ext x; exact (hJ0d x).deriv
      rw [this]; simp
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      set k := (σ⁻¹ ^ (j + 1)) i with hk
      have hσ : σ k = (σ⁻¹ ^ j) i := by
        rw [hk, pow_succ', Equiv.Perm.mul_apply]; exact σ.apply_symm_apply _
      have hw0 : J (j + 1) 0 = b k := hJv (j + 1) hj
      have hwd := hJ.diff (j + 1) hj
      have hd1 : ∀ x ∈ ball (0 : ℂ) 1, deriv (J j) x = 2 * J (j + 1) x * deriv (J (j + 1)) x := by
        intro x hx
        have h4 := (((hwd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt).pow 2).add_const c
        have h5 := h4.congr_of_eventuallyEq (f₁ := J j) (by
          filter_upwards [isOpen_ball.mem_nhds hx] with t ht using (hJ.step j (by omega) t ht).symm)
        rw [h5.deriv]; push_cast; ring
      have hd2 : deriv (deriv (J j)) 0 = 2 * deriv (J (j + 1)) 0 * deriv (J (j + 1)) 0 +
          2 * J (j + 1) 0 * deriv (deriv (J (j + 1))) 0 := by
        have h4 : deriv (J j) =ᶠ[𝓝 0] fun x => 2 * J (j + 1) x * deriv (J (j + 1)) x := by
          filter_upwards [isOpen_ball.mem_nhds h0] with x hx using hd1 x hx
        rw [h4.deriv_eq]
        exact (((hwd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.const_mul 2).mul
          (((hwd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)).deriv
      have hbk := h.ne k
      have hn := hne (j + 1) hj 0 h0
      rw [← hσ, h.coef k, hβ, hd2, hd1 0 h0, hw0]
      field_simp; ring
  have h4 := key P le_rfl
  obtain ⟨h5, -, -, h6⟩ := hJ.koebe one_pos hr hJ0 (le_refl P)
  rw [hper] at h4
  rw [hJv P le_rfl, hper] at h5
  set l := deriv (orbit c P) (b i) with hl
  have hl0 : l ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hn := hne P le_rfl 0 h0
  set D := deriv (J P) 0 with hD
  have h7 : a i * r * (l - 1) = l * (deriv (deriv (J P)) 0 / D) := by
    linear_combination -l * h4 + a i * h5
  have h8 : ‖deriv (deriv (J P)) 0 / D‖ ≤ 800000 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hn)]; simpa using h6
  have h9 : ‖a i‖ * r * ‖l - 1‖ ≤ 1600000 := by
    have : ‖a i * r * (l - 1)‖ ≤ 2 * 800000 := by rw [h7, norm_mul]; gcongr
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
    linarith
  rw [le_div_iff₀ hδ]
  refine le_trans ?_ h9
  gcongr

end

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

/-- The size of the loss that all steps can bear is a power of the number of marks. -/
theorem small_enough {C R₀ : ℝ} (N : ℕ) (hC : 1 ≤ C) (hR : 1 ≤ R₀) : ∃ (κ : ℝ) (e : ℕ), 0 < κ ∧ ∀ P : ℕ, 0 < P →
    ∀ d r₁ T₀ η₁ δ ρ L : ℝ, r₁ = 1 / (C * P) → d = r₁ / 2 → T₀ = d / (4 * R₀) → η₁ = d * r₁ / (32 * R₀ ^ 2 * (N + 1)) →
      δ = T₀ * η₁ / 8 → ρ = δ / (8 * R₀) → L ≤ κ / P ^ e →
        P * L ≤ T₀ ^ 2 * (δ ^ N / C) * ((ρ / (400 * R₀)) ^ 2 * (Real.pi * (ρ / 2) ^ 2)) := by
  have hC0 : 0 < C := by linarith
  have hR0 : 0 < R₀ := by linarith
  have hpi := Real.pi_pos
  set tT : ℝ := 1 / (8 * C * R₀) with htT
  set tδ : ℝ := tT * (1 / (2 * C) * (1 / C) / (32 * R₀ ^ 2 * (N + 1))) / 8 with htδ
  set tρ : ℝ := tδ / (8 * R₀) with htρ
  refine ⟨tT ^ 2 * (tδ ^ N / C) * ((tρ / (400 * R₀)) ^ 2 * (Real.pi * (tρ / 2) ^ 2)), 15 + 3 * N, by positivity, ?_⟩
  intro P hP d r₁ T₀ η₁ δ ρ L hr₁ hd hT hη hδ hρ hL
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have e1 : T₀ = tT / P := by rw [hT, hd, hr₁, htT]; field_simp; norm_num
  have e2 : δ = tδ / P ^ 3 := by rw [hδ, hη, e1, hd, hr₁, htδ]; field_simp
  have e3 : ρ = tρ / P ^ 3 := by rw [hρ, e2, htρ]; field_simp
  have h1 : P * L ≤ P * ((tT ^ 2 * (tδ ^ N / C) * ((tρ / (400 * R₀)) ^ 2 * (Real.pi * (tρ / 2) ^ 2))) / P ^ (15 + 3 * N)) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  have e4 : (P : ℝ) ^ (15 + 3 * N) = P * P ^ 2 * (P ^ 3) ^ N * (P ^ 3) ^ 2 * (P ^ 3) ^ 2 := by
    rw [← pow_mul, ← pow_mul]; ring
  clear_value tρ tδ tT
  rw [e1, e2, e3, e4, div_pow, div_pow tδ]
  field_simp

omit [Fintype ι] in
theorem Marks.orbit_back (h : Marks c σ β a b) (i : ι) : ∀ j, orbit c j (b ((σ⁻¹ ^ j) i)) = b i := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [RayLanding.orbit_add']
    show orbit c j (b ((σ⁻¹ ^ (j + 1)) i) ^ 2 + c) = _
    rw [h.back, ih]

/-- The inverse branches along the cycle extend to a large ball. -/
theorem Marks.extend_chain (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) (h0 : ∑ i, a i = 0) {L : ℝ} (hL0' : 0 ≤ L)
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {P : ℕ} (hP : 0 < P) {o : ι} {s : ℝ} (hg : Good c σ b P o s)
    {R₀ d r₁ μ η₁ T₀ δ ρ : ℝ} {N : ℕ} {B : Finset ℂ} (hB : B.card ≤ N) (hR : 2 ≤ R₀)
    (hz : Sizes N d R₀ r₁ T₀ η₁ δ ρ) (hdP : d ≤ 1 / (2 * P)) (hμ : 0 < μ)
    (hLB : ∀ x : ℂ, ‖x‖ ≤ R₀ → (∀ z ∈ B, δ ≤ ‖x - z‖) →
      (∀ i, b o + s * x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (fun x => b o + s * x) x‖)
    (hL0 : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ r₁ →
      (∀ i, b o + s * x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (fun x => b o + s * x) x‖)
    (hsmall : P * L ≤ T₀ ^ 2 * μ * ((ρ / (400 * R₀)) ^ 2 * (Real.pi * (ρ / 2) ^ 2))) :
    ∀ j ≤ P, ∃ J : ℕ → ℂ → ℂ, (J 0 = fun x => b o + s * x) ∧ Chain c J j (R₀ - j / (2 * P)) ∧
      ∀ l ≤ j, J l 0 = b ((σ⁻¹ ^ l) o) := by
  obtain ⟨hs, -, J', hJ'0, hJ', hJ'v⟩ := hg
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hder : ∀ x, deriv (fun x : ℂ => b o + s * x) x ≠ 0 := by
    intro x
    have : HasDerivAt (fun x : ℂ => b o + s * x) s x := by
      simpa using ((hasDerivAt_id x).const_mul (s : ℂ)).const_add (b o)
    rw [this.deriv]; exact hs'
  have hrad : ∀ j : ℕ, j ≤ P → (j : ℝ) / (2 * P) ≤ 1 / 2 := by
    intro j hj
    have : (j : ℝ) ≤ P := by exact_mod_cast hj
    rw [div_le_iff₀ (by positivity)]; linarith
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ x => b o + s * x, rfl, ⟨fun j _ => by fun_prop, fun j hj => by omega⟩, fun l hl => ?_⟩
    obtain rfl : l = 0 := by omega
    simp
  | succ j ih =>
    intro hj
    obtain ⟨J, hJ0, hJ, hJv⟩ := ih (by omega)
    have h1 := hrad (j + 1) hj
    have h2 : ((j + 1 : ℕ) : ℝ) / (2 * P) = j / (2 * P) + 1 / (2 * P) := by push_cast; ring
    have h3 : 0 < 1 / (2 * (P : ℝ)) := by positivity
    by_cases hcr : ∀ x ∈ ball (0 : ℂ) (R₀ - (j + 1 : ℕ) / (2 * P)), J j x ≠ c
    · obtain ⟨J₁, hJ1, hJ2, hJ3⟩ := (hJ.mono le_rfl (by linarith)).extend (by linarith) hcr
        (w := b ((σ⁻¹ ^ (j + 1)) o)) (by rw [hJv j le_rfl]; exact h.back o j)
      refine ⟨J₁, by rw [hJ1 0 (by omega), hJ0], hJ3, fun l hl => ?_⟩
      rcases Nat.lt_or_ge j l with hjl | hjl
      · obtain rfl : l = j + 1 := by omega
        exact hJ2
      · rw [hJ1 l hjl]; exact hJv l hjl
    · exfalso
      push Not at hcr
      obtain ⟨xs, hxs, hxs1⟩ := hcr
      rw [mem_ball_zero_iff] at hxs
      have hxs2 : 1 ≤ ‖xs‖ := by
        by_contra hlt
        push Not at hlt
        have hxb : xs ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
        have h4 := (hJ'.mono (by omega : j ≤ P) le_rfl).unique (hJ.mono le_rfl (by linarith : (1 : ℝ) ≤ _)) one_pos
          (fun x _ => by rw [hJ'0]; exact hder x) (fun x _ => by rw [hJ0, hJ'0])
          (fun l hl => by rw [hJv l hl, hJ'v l (by omega)]) j le_rfl hxb
        exact hJ'.ne_critical (fun x _ => by rw [hJ'0]; exact hder x) j (by omega) xs hxb (by rw [← h4, hxs1])
      refine h.no_critical_value hβ h0 hL hJ hJ0 hs' ⟨o, rfl⟩ ⟨_, hJv j le_rfl⟩ hxs1 hxs2 (d := d) (by linarith)
        (by have : (0 : ℝ) ≤ j / (2 * P) := by positivity
            linarith) hB hz hμ (by rw [hJ0]; exact hLB) (by rw [hJ0]; exact hL0) (le_trans ?_ hsmall)
      have : ((j + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast hj
      gcongr

/-- No other mark is close at this scale. -/
theorem Marks.far_marks (h : Marks c σ β a b) (hβ : ∀ i, β i = 1) (h0 : ∑ i, a i = 0) {L : ℝ}
    (hL : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect β a b c z ≤ L)
    {P : ℕ} (hper : ∀ i, (σ⁻¹ ^ P) i = i) {o : ι} {s : ℝ} (hs : 0 < s) (hsep : ∀ i, i ≠ o → s ≤ ‖b i - b o‖)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hlam : δ₀ ≤ ‖deriv (orbit c P) (b o) - 1‖)
    {R₀ r₁ μ η₁ T₀ δ ρ : ℝ} {N : ℕ} {B : Finset ℂ} (hB : B.card ≤ N) (hR : 1000 + 60000000 / δ₀ ≤ R₀)
    (hz : Sizes N (r₁ / 2) R₀ r₁ T₀ η₁ δ ρ) (hμ : 0 < μ)
    (hLB : ∀ x : ℂ, ‖x‖ ≤ R₀ → (∀ z ∈ B, δ ≤ ‖x - z‖) →
      (∀ i, b o + s * x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (fun x => b o + s * x) x‖)
    (hL1 : ∀ l, ‖(b l - b o) / s‖ ≤ R₀ → ∀ x : ℂ, x ≠ (b l - b o) / s → ‖x - (b l - b o) / s‖ ≤ r₁ →
      (∀ i, b o + s * x ≠ b i) ∧ μ ≤ ‖pull (diff β a b) (fun x => b o + s * x) x‖)
    (hsmall : P * L ≤ T₀ ^ 2 * μ * ((ρ / (400 * R₀)) ^ 2 * (Real.pi * (ρ / 2) ^ 2)))
    {J : ℕ → ℂ → ℂ} (hJ0 : J 0 = fun x => b o + s * x) (hJ : Chain c J P (R₀ - 1 / 2))
    (hJv : ∀ j ≤ P, J j 0 = b ((σ⁻¹ ^ j) o)) : ∀ l, l ≠ o → 200 < ‖(b l - b o) / s‖ := by
  intro l hl
  by_contra hle
  push Not at hle
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hq : 0 < 60000000 / δ₀ := by positivity
  set y := (b l - b o) / s with hy
  have hsy : b o + s * y = b l := by rw [hy]; field_simp; ring
  have hy1 : 1 ≤ ‖y‖ := by
    rw [hy, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, le_div_iff₀ hs, one_mul]; exact hsep l hl
  have h0r : ‖(b o - b o) / (s : ℂ)‖ ≤ R₀ := by rw [sub_self, zero_div, norm_zero]; linarith
  obtain ⟨k, hk⟩ := h.mark_to_mark hβ h0 hL hJ hJ0 hs' ⟨o, rfl⟩ ⟨_, hJv P le_rfl⟩ (y := y)
    ⟨l, by rw [hJ0]; exact hsy⟩ hy1 (by linarith) (by linarith) hB hz hμ (by rw [hJ0]; exact hLB)
    (fun x hx hx1 => by
      have := hL1 o h0r x (by rwa [sub_self, zero_div]) (by rwa [sub_self, zero_div, sub_zero])
      rw [hJ0]; exact this)
    (fun x hx hx1 => by rw [hJ0]; exact hL1 l (by linarith) x hx hx1) hsmall
  have hyb : y ∈ ball (0 : ℂ) (R₀ - 1 / 2) := by rw [mem_ball_zero_iff]; linarith
  have h1 := hJ.orbit_eq hyb P le_rfl
  rw [hk, hJ0] at h1
  have h2 := h.orbit_back k P
  rw [hper] at h2
  have h3 : J P y = b l := by rw [hk, ← h2, h1]; exact hsy
  obtain ⟨h4, -, h5, -⟩ := hJ.koebe (by linarith) hs hJ0 (le_refl P)
  have h6 := h5 y (by linarith)
  rw [hJv P le_rfl, hper] at h4 h6
  rw [h3] at h6
  set D := deriv (J P) 0 with hD
  set lam := deriv (orbit c P) (b o) with hlamdef
  have hD0 : 0 < ‖D‖ := norm_pos_iff.2 fun e => hs' (by rw [← h4, e, mul_zero])
  have h7 : b l - b o - D * y = D * ((lam - 1) * y) := by
    have : b l - b o = s * y := by rw [← hsy]; ring
    rw [this, ← h4]; ring
  rw [h7, norm_mul, norm_mul] at h6
  have h8 : ‖lam - 1‖ * ‖y‖ ≤ 300000 * ‖y‖ ^ 2 / (R₀ - 1 / 2) := by
    have : ‖D‖ * (‖lam - 1‖ * ‖y‖) ≤ ‖D‖ * (300000 * ‖y‖ ^ 2 / (R₀ - 1 / 2)) := h6.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this hD0
  rw [le_div_iff₀ (by linarith)] at h8
  have h9 : δ₀ * (R₀ - 1 / 2) ≤ 300000 * ‖y‖ := by
    have h10 : (δ₀ * (R₀ - 1 / 2)) * ‖y‖ ≤ (300000 * ‖y‖) * ‖y‖ := by
      calc _ = δ₀ * ‖y‖ * (R₀ - 1 / 2) := by ring
        _ ≤ ‖lam - 1‖ * ‖y‖ * (R₀ - 1 / 2) := by gcongr; linarith
        _ ≤ _ := h8.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_right h10 (by linarith)
  have h11 : δ₀ * (60000000 / δ₀) = 60000000 := by field_simp
  have h12 : δ₀ * (60000000 / δ₀) < δ₀ * (R₀ - 1 / 2) := by gcongr; linarith
  linarith

end

section

variable {ι : Type*} [Fintype ι] {c : ℂ} {σ : Equiv.Perm ι} {β a b : ι → ℂ}

omit [Fintype ι] in
/-- Going once more around the cycle: the branches of level up to `2 * P` exist on a smaller ball. -/
theorem double_chain {P : ℕ} (hper : ∀ i, (σ⁻¹ ^ P) i = i) {o : ι} {s R : ℝ}
    (hs : 0 < s) (hlam : 1 ≤ ‖deriv (orbit c P) (b o)‖) (hR : 60000000 ≤ R)
    {J : ℕ → ℂ → ℂ} (hJ0 : J 0 = fun x => b o + s * x) (hJ : Chain c J P R)
    (hJv : ∀ j ≤ P, J j 0 = b ((σ⁻¹ ^ j) o)) :
    ∃ J' : ℕ → ℂ → ℂ, (∀ j ≤ P, J' j = J j) ∧ Chain c J' (P + P) 200 ∧ ∀ j ≤ P + P, J' j 0 = b ((σ⁻¹ ^ j) o) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨h4, -, h5, -⟩ := hJ.koebe (by linarith) hs hJ0 (le_refl P)
  rw [hJv P le_rfl, hper] at h4 h5
  set D := deriv (J P) 0 with hD
  have hDs : ‖D‖ ≤ s := by
    have h6 : ‖deriv (orbit c P) (b o)‖ * ‖D‖ = s := by
      rw [← norm_mul, h4, Complex.norm_real, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg D]
  set κ : ℂ → ℂ := fun x => (J P x - b o) / s with hκ
  have hsub : ball (0 : ℂ) 200 ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hκd : DifferentiableOn ℂ κ (ball 0 200) := (((hJ.diff P le_rfl).mono hsub).sub_const _).div_const _
  have hκm : MapsTo κ (ball 0 200) (ball 0 R) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    have h6 := h5 x (by linarith)
    have h7 : ‖J P x - b o‖ ≤ s * (‖x‖ + 300000 * ‖x‖ ^ 2 / R) := by
      have h8 := norm_add_le (J P x - b o - D * x) (D * x)
      rw [sub_add_cancel, norm_mul] at h8
      calc _ ≤ 300000 * ‖D‖ * ‖x‖ ^ 2 / R + ‖D‖ * ‖x‖ := by linarith
        _ = ‖D‖ * (‖x‖ + 300000 * ‖x‖ ^ 2 / R) := by ring
        _ ≤ _ := by gcongr
    have h9 : 300000 * ‖x‖ ^ 2 / R ≤ 200 := by
      rw [div_le_iff₀ (by linarith)]
      have : ‖x‖ ^ 2 ≤ 200 ^ 2 := by gcongr
      nlinarith
    show ‖(J P x - b o) / s‖ < R
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_lt_iff₀ hs]
    nlinarith
  have hκ0 : κ 0 = 0 := by simp only [hκ]; rw [hJv P le_rfl, hper, sub_self, zero_div]
  refine ⟨fun j => if j ≤ P then J j else fun x => J (j - P) (κ x), fun j hj => if_pos hj, ⟨fun j hj => ?_, fun j hj x hx => ?_⟩,
    fun j hj => ?_⟩
  · by_cases hjP : j ≤ P
    · simp only [if_pos hjP]; exact (hJ.diff j hjP).mono hsub
    · simp only [if_neg hjP]; exact (hJ.diff (j - P) (by omega)).comp hκd hκm
  · rcases Nat.lt_trichotomy j P with hjP | hjP | hjP
    · simp only [if_pos hjP.le, if_pos (by omega : j + 1 ≤ P)]; exact hJ.step j hjP x (hsub hx)
    · subst hjP
      simp only [if_pos le_rfl, if_neg (by omega : ¬ j + 1 ≤ j), Nat.add_sub_cancel_left]
      have h6 := hJ.step 0 (by omega) (κ x) (hκm hx)
      rw [zero_add] at h6
      rw [h6, hJ0]
      simp only [hκ]; field_simp; ring
    · simp only [if_neg (by omega : ¬ j ≤ P), if_neg (by omega : ¬ j + 1 ≤ P)]
      rw [show j + 1 - P = j - P + 1 by omega]
      exact hJ.step (j - P) (by omega) (κ x) (hκm hx)
  · by_cases hjP : j ≤ P
    · simp only [if_pos hjP]; exact hJv j hjP
    · simp only [if_neg hjP]
      rw [hκ0, hJv _ (by omega)]
      congr 1
      conv_rhs => rw [show j = (j - P) + P by omega, pow_add, Equiv.Perm.mul_apply, hper]

/-- A better radius at every mark, from large balls at the base mark. -/
theorem Marks.good_of_chain (h : Marks c σ β a b) {P : ℕ} {o : ι} {s : ℝ} (hs : 0 < s)
    {J : ℕ → ℂ → ℂ} (hJ0 : J 0 = fun x => b o + s * x) (hJ : Chain c J (P + P) 200)
    (hJv : ∀ j ≤ P + P, J j 0 = b ((σ⁻¹ ^ j) o)) (hfar : ∀ l, l ≠ o → 200 < ‖(b l - b o) / s‖) {j : ℕ} (hj : j ≤ P) :
    Good c σ b P ((σ⁻¹ ^ j) o) (8 * s / ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨h4, h5, -, -⟩ := hJ.koebe (by norm_num) hs hJ0 (by omega : j ≤ P + P)
  rw [hJv j (by omega)] at h4 h5
  set D := deriv (J j) 0 with hD
  set d := ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖ with hd
  have hdD : d * ‖D‖ = s := by rw [hd, ← norm_mul, h4, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hd0 : 0 < d := by
    rcases (norm_nonneg (deriv (orbit c j) (b ((σ⁻¹ ^ j) o)))).eq_or_lt with h6 | h6
    · exfalso; rw [← hd] at h6; rw [← h6, zero_mul] at hdD; exact hs.ne hdD
    · exact h6
  set r := 8 * s / d with hr
  have hr0 : 0 < r := by positivity
  have hrD : r = 8 * ‖D‖ := by rw [hr, ← hdD]; field_simp
  have hD0 : 0 < ‖D‖ := by linarith
  set q := b ((σ⁻¹ ^ j) o) with hq
  have hoq : orbit c j q = b o := h.orbit_back o j
  have hsurj : ∀ ζ : ℂ, ‖ζ - q‖ < r → ∃ x ∈ ball (0 : ℂ) 200, J j x = ζ ∧ (orbit c j ζ - b o) / s = x := by
    intro ζ hζ
    obtain ⟨x, hx, hx1⟩ := h5 ζ (by linarith)
    refine ⟨x, hx, hx1, ?_⟩
    have h6 := hJ.orbit_eq hx j (by omega)
    rw [hx1, hJ0] at h6
    rw [h6]; field_simp; ring
  refine ⟨hr0, fun k hk => ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, hx1, hx2⟩ := hsurj (b k) hlt
    obtain ⟨l, hl⟩ : ∃ l, orbit c j (b k) = b l := by
      have : ∀ j : ℕ, ∃ l, orbit c j (b k) = b l := by
        intro j
        induction j with
        | zero => exact ⟨k, rfl⟩
        | succ j ih =>
          obtain ⟨l, hl⟩ := ih
          refine ⟨σ l, ?_⟩
          show orbit c j (b k) ^ 2 + c = _
          rw [hl, h.step]
      exact this j
    rw [hl] at hx2
    have hlo : l = o := by
      by_contra hne
      have := hfar l hne
      rw [hx2] at this
      rw [mem_ball_zero_iff] at hx; linarith
    rw [hlo, sub_self, zero_div] at hx2
    rw [← hx2, hJv j (by omega)] at hx1
    exact hk (h.inj hx1.symm)
  · set ψ : ℂ → ℂ := fun w => (orbit c j (q + r * w) - b o) / s with hψ
    have hnear : ∀ w ∈ ball (0 : ℂ) 1, ‖(q + r * w) - q‖ < r := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith
    have hψm : MapsTo ψ (ball 0 1) (ball 0 200) := by
      intro w hw
      obtain ⟨x, hx, -, hx2⟩ := hsurj _ (hnear w hw)
      show (orbit c j (q + r * w) - b o) / s ∈ _
      rw [hx2]; exact hx
    have hψd : Differentiable ℂ ψ :=
      (((JuliaExterior.differentiable_orbit c j).comp (by fun_prop)).sub_const _).div_const _
    have hψ0 : ψ 0 = 0 := by simp only [hψ]; rw [mul_zero, add_zero, hoq, sub_self, zero_div]
    have hch : Chain c (fun l w => J (j + l) (ψ w)) P 1 :=
      ⟨fun l hl => (hJ.diff (j + l) (by omega)).comp hψd.differentiableOn hψm,
        fun l hl w hw => hJ.step (j + l) (by omega) (ψ w) (hψm hw)⟩
    refine ⟨fun l => if l = 0 then fun w => q + r * w else fun w => J (j + l) (ψ w), if_pos rfl,
      hch.congr fun l hl => ?_, fun l hl => ?_⟩
    · by_cases hl0 : l = 0
      · subst hl0
        intro w hw
        obtain ⟨x, hx, hx1, hx2⟩ := hsurj _ (hnear w hw)
        show q + r * w = J (j + 0) (ψ w)
        rw [show ψ w = x from hx2, add_zero, hx1]
      · simp only [if_neg hl0]; exact fun _ _ => rfl
    · by_cases hl0 : l = 0
      · subst hl0; simp [hq]
      · simp only [if_neg hl0]
        rw [hψ0, hJv _ (by omega), add_comm j l, pow_add, Equiv.Perm.mul_apply]

/-- The supremum of the good radii. -/
noncomputable def rad (c : ℂ) (σ : Equiv.Perm ι) (b : ι → ℂ) (P : ℕ) (i : ι) : ℝ := sSup {r | Good c σ b P i r}

omit [Fintype ι] in
theorem Good.le_rad {P : ℕ} (hP : 0 < P) {i : ι} {r : ℝ} (h : Good c σ b P i r) : r ≤ rad c σ b P i :=
  le_csSup ⟨‖c - b i‖, fun _ hr => Good.le hP hr⟩ h

theorem Marks.good_of_lt (h : Marks c σ β a b) {P : ℕ} {i : ι} {r : ℝ} (h0 : 0 < r) (hr : r < rad c σ b P i) :
    Good c σ b P i r := by
  obtain ⟨r', hr', hlt⟩ := exists_lt_of_lt_csSup (h.exists_good P i) hr
  exact Good.mono hr' h0 hlt.le

/-- **The loss of mass of an invariant differential is at least a power of the number of marks**, when
the multiplier stays away from one. -/
theorem loss_ge {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∃ (κ : ℝ) (e : ℕ), 0 < κ ∧ ∀ (ι : Type) [Fintype ι] (P : ℕ) (c : ℂ)
    (σ : Equiv.Perm ι) (a b : ι → ℂ) (o : ι) (L : ℝ), 0 < P → Fintype.card ι = P → Marks c σ (fun _ => 1) a b →
    ∑ i, a i = 0 → (∀ i, (σ⁻¹ ^ P) i = i) → (∀ k, ∃ j < P, (σ⁻¹ ^ j) o = k) →
    (∀ i, 1 ≤ ‖deriv (orbit c P) (b i)‖ ∧ ‖deriv (orbit c P) (b i)‖ ≤ 2 ∧ δ₀ ≤ ‖deriv (orbit c P) (b i) - 1‖) →
    (∀ j ≤ P, ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖ ≤ 2) → 0 ≤ L →
    (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) → ∫ z in K, defect (fun _ => 1) a b c z ≤ L) →
      κ / P ^ e < L := by
  set A : ℝ := 1600000 / δ₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set R₀ : ℝ := 60001000 + 60000000 / δ₀ with hR₀
  have hq : 0 < 60000000 / δ₀ := by positivity
  have hR1 : 1 ≤ R₀ := by linarith
  obtain ⟨C, N, hC, hlow⟩ := lower_diff hR1 hA0
  obtain ⟨κ, e, hκ, hsmall⟩ := small_enough N hC hR1
  refine ⟨κ, e, hκ, fun ι _ P c σ a b o L hP hcard h h0 hper htrans hlam hbase hL0 hL => ?_⟩
  by_contra hle
  push Not at hle
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  -- the scale
  have hdpos : ∀ j, 0 < ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖ := by
    intro j
    rw [norm_pos_iff, deriv_orbit_eq_prod, Finset.prod_ne_zero_iff]
    have hm : ∀ m : ℕ, ∃ l, orbit c m (b ((σ⁻¹ ^ j) o)) = b l := by
      intro m
      induction m with
      | zero => exact ⟨_, rfl⟩
      | succ m ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨σ l, ?_⟩
        show orbit c m _ ^ 2 + c = _
        rw [hl, h.step]
    intro m _
    obtain ⟨l, hl⟩ := hm m
    rw [hl]; exact mul_ne_zero two_ne_zero (h.ne l)
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.range P)
    (fun j => rad c σ b P ((σ⁻¹ ^ j) o) * ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖) ⟨0, Finset.mem_range.2 hP⟩
  rw [Finset.mem_range] at hj₀
  have hradpos : ∀ i, 0 < rad c σ b P i := fun i => by
    obtain ⟨r, hr⟩ := h.exists_good P i; exact hr.1.trans_le (hr.le_rad hP)
  set s : ℝ := rad c σ b P ((σ⁻¹ ^ j₀) o) * ‖deriv (orbit c j₀) (b ((σ⁻¹ ^ j₀) o))‖ / 4 with hs
  have hs0 : 0 < s := by have := hradpos ((σ⁻¹ ^ j₀) o); have := hdpos j₀; positivity
  have hgood : ∀ j < P, Good c σ b P ((σ⁻¹ ^ j) o) (2 * s / ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖) := by
    intro j hj
    have h1 := hmin j (Finset.mem_range.2 hj)
    have h2 := hdpos j
    refine h.good_of_lt (by positivity) ?_
    rw [div_lt_iff₀ h2]
    have : 4 * s ≤ rad c σ b P ((σ⁻¹ ^ j) o) * ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖ := by
      refine le_trans (le_of_eq ?_) h1; rw [hs]; ring
    linarith
  have hge : ∀ j < P, s ≤ 2 * s / ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖ := by
    intro j hj
    rw [le_div_iff₀ (hdpos j)]
    have := hbase j hj.le
    nlinarith
  have hsep : ∀ k l, k ≠ l → s ≤ ‖b k - b l‖ := by
    intro k l hkl
    obtain ⟨j, hj, rfl⟩ := htrans l
    exact (hge j hj).trans ((hgood j hj).2.1 k hkl)
  have hcoef : ∀ k, ‖a k‖ * s ≤ A := by
    intro k
    obtain ⟨j, hj, rfl⟩ := htrans k
    obtain ⟨h1, h2, h3⟩ := hlam ((σ⁻¹ ^ j) o)
    refine le_trans ?_ (h.coef_le (fun _ => rfl) (hgood j hj) (hper _) hδ₀ h1 h2 h3)
    have := hge j hj
    gcongr
  have hbaseg : Good c σ b P o s := by
    have h1 := hgood 0 hP
    rw [pow_zero, Equiv.Perm.one_apply] at h1
    exact h1.mono hs0 (by have := hge 0 hP; rwa [pow_zero, Equiv.Perm.one_apply] at this)
  -- the differential in the scaled coordinate
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  set ξ : ι → ℂ := fun i => (b i - b o) / s with hξ
  set α : ι → ℂ := fun i => s * a i with hα
  have hξsep : ∀ i j, i ≠ j → 1 ≤ ‖ξ i - ξ j‖ := by
    intro i j hij
    have : ξ i - ξ j = (b i - b j) / s := by simp only [hξ]; ring
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le, le_div_iff₀ hs0, one_mul]
    exact hsep i j hij
  have hαle : ∀ i, ‖α i‖ ≤ A := by
    intro i; simp only [hα]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_comm]; exact hcoef i
  have hξo : ξ o = 0 := by simp [hξ]
  obtain ⟨B, hB, hB1, hB2⟩ := hlow ι ξ α hξsep hαle o hξo
  have hpull : ∀ x, pull (diff (fun _ => 1) a b) (fun x => b o + s * x) x = diff (fun _ => 1) α ξ x := by
    intro x
    have h1 : HasDerivAt (fun x : ℂ => b o + s * x) s x := by
      simpa using ((hasDerivAt_id x).const_mul (s : ℂ)).const_add (b o)
    simp only [pull]
    rw [h1.deriv, diff, diff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : b o + s * x - b i = s * (x - ξ i) := by simp only [hξ]; field_simp; ring
    rw [h2]
    rcases eq_or_ne (x - ξ i) 0 with h3 | h3
    · rw [h3]; simp
    · simp only [hα]; field_simp
  have hmark : ∀ x i, x ≠ ξ i ↔ b o + s * x ≠ b i := by
    intro x i
    rw [not_iff_not]
    constructor
    · rintro rfl; simp only [hξ]; field_simp; ring
    · intro h1; simp only [hξ]; rw [← h1]; field_simp; ring
  -- the constants
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 / (C * P) := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = r₁ / 2 / (4 * R₀) := ⟨_, rfl⟩
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : ℝ, η₁ = r₁ / 2 * r₁ / (32 * R₀ ^ 2 * (N + 1)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = T₀ * η₁ / 8 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = δ / (8 * R₀) := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁P : r₁ ≤ 1 / P := by
    rw [hr₁]; gcongr; exact le_mul_of_one_le_left (by linarith) hC
  have hr₁1 : r₁ ≤ 1 := hr₁P.trans (by rw [div_le_one (by linarith)]; exact hP1)
  have hz : Sizes N (r₁ / 2) R₀ r₁ T₀ η₁ δ ρ := sizes hR1 (by linarith) (by linarith) hr₁0 hr₁1 hT₀ hη₁ hδ hρ
  have hsm := hsmall P hP (r₁ / 2) r₁ T₀ η₁ δ ρ L hr₁ rfl hT₀ hη₁ hδ hρ hle
  have hδ0 := hz.δ0
  have hδ1 : δ ≤ 1 := by have := hz.δT; have := hz.T4; linarith
  set μ : ℝ := δ ^ N / C with hμ
  have hμ0 : 0 < μ := by positivity
  have hμC : μ ≤ 1 / C := by rw [hμ]; gcongr; exact pow_le_one₀ hδ0.le hδ1
  have hLB : ∀ x : ℂ, ‖x‖ ≤ R₀ → (∀ z ∈ B, δ ≤ ‖x - z‖) →
      (∀ i, b o + s * x ≠ b i) ∧ μ ≤ ‖pull (diff (fun _ => 1) a b) (fun x => b o + s * x) x‖ := by
    intro x hx hxB
    obtain ⟨h1, h2⟩ := hB1 δ hδ0 hδ1 x hx hxB
    exact ⟨fun i => (hmark x i).1 (h1 i), by rw [hpull]; exact h2⟩
  have hL1 : ∀ l, ‖(b l - b o) / s‖ ≤ R₀ → ∀ x : ℂ, x ≠ (b l - b o) / s → ‖x - (b l - b o) / s‖ ≤ r₁ →
      (∀ i, b o + s * x ≠ b i) ∧ μ ≤ ‖pull (diff (fun _ => 1) a b) (fun x => b o + s * x) x‖ := by
    intro l hl x hx hx1
    obtain ⟨h1, h2⟩ := hB2 l hl x hx (by rw [hcard, ← hr₁]; exact hx1)
    exact ⟨fun i => (hmark x i).1 (h1 i), by rw [hpull]; exact hμC.trans h2⟩
  obtain ⟨J, hJ0, hJ, hJv⟩ := h.extend_chain (fun _ => rfl) h0 hL0 hL hP hbaseg hB (by linarith) hz (by
      calc r₁ / 2 ≤ 1 / P / 2 := by gcongr
        _ = _ := by field_simp) hμ0 hLB (fun x hx hx1 => hL1 o (by rw [sub_self, zero_div, norm_zero]; linarith) x
      (by rwa [sub_self, zero_div]) (by rwa [sub_self, zero_div, sub_zero])) hsm P le_rfl
  have hJ' : Chain c J P (R₀ - 1 / 2) := hJ.mono le_rfl (by
    have : (P : ℝ) / (2 * P) = 1 / 2 := by field_simp
    rw [this])
  obtain ⟨l1, l2, l3⟩ := hlam o
  have hfar := h.far_marks (fun _ => rfl) h0 hL hper hs0 (fun i hi => hsep i o hi) hδ₀ l3 hB (by linarith) hz hμ0
    hLB hL1 hsm hJ0 hJ' hJv
  obtain ⟨J₂, hJ₂, hJ₂c, hJ₂v⟩ := double_chain hper hs0 l1 (by linarith) hJ0 hJ' hJv
  have hfin := (h.good_of_chain hs0 (by rw [hJ₂ 0 (by omega), hJ0]) hJ₂c hJ₂v hfar hj₀.le).le_rad hP
  rw [div_le_iff₀ (hdpos j₀)] at hfin
  have : 4 * s = rad c σ b P ((σ⁻¹ ^ j₀) o) * ‖deriv (orbit c j₀) (b ((σ⁻¹ ^ j₀) o))‖ := by rw [hs]; ring
  linarith

end

section

open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites AttractingParameters
open ComponentEdges

/-- If the multiplier stalls, the invariant differential of the cycle has simple coefficients that
add up to zero. -/
theorem exists_marks_of_stall {n : ℕ} {c : ℂ} {ζ : ℂ → ℂ} (hζ : DifferentiableAt ℂ ζ c)
    (hfix : ∀ᶠ w in 𝓝 c, orbit w (n + 1) (ζ w) = ζ w) (hex : Exact (n + 1) c (ζ c))
    (h1 : deriv (orbit c (n + 1)) (ζ c) ≠ 1) (h0 : deriv (orbit c (n + 1)) (ζ c) ≠ 0)
    (hd : HasDerivAt (fun w => deriv (orbit w (n + 1)) (ζ w)) 0 c) :
    ∃ a : Fin (n + 1) → ℂ, ∑ i, a i = 0 ∧
      Marks c (finRotate (n + 1)) (fun _ => 1) a fun i : Fin (n + 1) => orbit c i (ζ c) := by
  have hne := orbit_ne_zero_of_deriv h0
  obtain ⟨a, ⟨haP, ha⟩, h⟩ := exists_marks hex hne h1
  obtain ⟨s, hs, hs1⟩ := hasDerivAt_moving_orbit hζ
  have hsP : s (n + 1) = s 0 := by
    have h2 : (fun w => orbit w (n + 1) (ζ w)) =ᶠ[𝓝 c] fun w => orbit w 0 (ζ w) := hfix
    exact (hs (n + 1)).unique ((hs 0).congr_of_eventuallyEq h2)
  have h2 : HasDerivAt (fun w => deriv (orbit w (n + 1)) (ζ w))
      (∑ i ∈ Finset.range (n + 1), (∏ j ∈ (Finset.range (n + 1)).erase i, 2 * orbit c j (ζ c)) • (2 * s i)) c := by
    have := HasDerivAt.fun_finsetProd (u := Finset.range (n + 1))
      (f := fun j w => 2 * orbit w j (ζ w)) (f' := fun j => 2 * s j) (x := c)
      fun i _ => (hs i).const_mul 2
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact deriv_orbit_eq_prod w (ζ w) (n + 1)
  have h3 : 0 = deriv (orbit c (n + 1)) (ζ c) * ∑ i ∈ Finset.range (n + 1), a i := by
    rw [hd.unique h2, sum_coef_eq hne haP ha hs1 hsP, Finset.mul_sum, deriv_orbit_eq_prod]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hne i (Finset.mem_range.1 hi)
    rw [← Finset.mul_prod_erase _ _ hi, smul_eq_mul]
    field_simp
  refine ⟨fun i => a i, ?_, h⟩
  rw [Fin.sum_univ_eq_sum_range a (n + 1)]
  exact (mul_eq_zero.1 h3.symm).resolve_left h0

/-- The mass that a repelling cycle loses is at most `4 π` times the logarithm of the multiplier. -/
theorem loss_le {n : ℕ} {c y : ℂ} (h0 : ∀ i < n + 1, orbit c i y ≠ 0) (hl : 1 ≤ ‖deriv (orbit c (n + 1)) y‖)
    {a : Fin (n + 1) → ℂ} (hs : ∑ i, a i = 0)
    (h : Marks c (finRotate (n + 1)) (fun _ => 1) a fun i : Fin (n + 1) => orbit c i y) (K : Set ℂ)
    (hK : IsCompact K) (hKb : ∀ z ∈ K, ∀ i : Fin (n + 1), z ^ 2 + c ≠ orbit c i y) :
    ∫ z in K, defect (fun _ => 1) a (fun i : Fin (n + 1) => orbit c i y) c z ≤
      4 * Real.pi * Real.log ‖deriv (orbit c (n + 1)) y‖ := by
  set v : Fin (n + 1) → ℝ := fun i => ∏ j ∈ Finset.range i, ‖2 * orbit c j y‖ with hv
  have hvpos : ∀ i, 0 < v i := fun i => Finset.prod_pos fun j hj =>
    norm_pos_iff.2 (mul_ne_zero two_ne_zero (h0 j (by have := Finset.mem_range.1 hj; omega)))
  refine (h.integral_defect_le hs hvpos hK hKb).trans ?_
  have hpi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstep : ∀ i : Fin (n + 1), 2 * ‖orbit c i y‖ * v i = ∏ j ∈ Finset.range (i + 1), ‖2 * orbit c j y‖ := by
    intro i
    rw [Finset.prod_range_succ, norm_mul 2 (orbit c i y), Complex.norm_two]; ring
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [hstep, norm_one, one_mul]
    have h1 : v (finRotate (n + 1) (Fin.last n)) = 1 := by simp [hv]
    rw [h1, div_one, ← norm_prod]
    show max 0 (Real.log ‖∏ j ∈ Finset.range (n + 1), 2 * orbit c j y‖) ≤ _
    rw [← deriv_orbit_eq_prod, max_eq_right (Real.log_nonneg hl)]
  · intro i _ hi
    have hin : (i : ℕ) ≠ n := fun e => hi (Fin.ext e)
    have h1 : v (finRotate (n + 1) i) = ∏ j ∈ Finset.range (i + 1), ‖2 * orbit c j y‖ := by
      simp only [hv, val_finRotate, if_neg hin]
    have h2 : 0 < v (finRotate (n + 1) i) := hvpos _
    rw [hstep, ← h1, div_self h2.ne', Real.log_one]; simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The multiplier of the cycles of exact period `P` does not stall in a ring of width `ρ` outside
the unit circle, away from one. -/
def MarginAt (δ ρ : ℝ) (P : ℕ) : Prop :=
  ∀ (c : ℂ) (ζ : ℂ → ℂ) (d : ℂ), AnalyticAt ℂ ζ c →
    (∀ᶠ w in 𝓝 c, orbit w P (ζ w) = ζ w) → Exact P c (ζ c) →
      1 < ‖mult P (c, ζ c)‖ → ‖mult P (c, ζ c)‖ < 1 + ρ → δ ≤ ‖mult P (c, ζ c) - 1‖ →
        HasDerivAt (fun w => mult P (w, ζ w)) d c → d ≠ 0

/-- **The multiplier does not stall in a ring whose width is a power of the period.** -/
theorem marginAt_power {δ : ℝ} (hδ : 0 < δ) : ∃ (κ : ℝ) (e : ℕ), 0 < κ ∧ κ ≤ 1 ∧ ∀ P : ℕ, 0 < P →
    MarginAt δ (κ / P ^ e) P := by
  obtain ⟨κ, e, hκ, hmain⟩ := loss_ge hδ
  have hpi := Real.pi_pos
  refine ⟨min (κ / (4 * Real.pi)) 1, e, by positivity, min_le_right _ _, fun P hP c ζ d h1 h2 h3 h4 h5 h6 h7 hd => ?_⟩
  subst hd
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := ⟨P - 1, by omega⟩
  set y := ζ c with hy
  set lam := deriv (orbit c (n + 1)) y with hlam
  have hP1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ e := one_le_pow₀ hP1
  have hl1 : 1 < ‖lam‖ := h4
  have hl2 : ‖lam‖ ≤ 2 := by
    have h8 : min (κ / (4 * Real.pi)) 1 / ((n + 1 : ℕ) : ℝ) ^ e ≤ 1 := by
      rw [div_le_one (by positivity)]; exact (min_le_right _ _).trans hpow
    have : ‖lam‖ < 1 + _ := h5
    linarith
  have hl0 : lam ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hne1 : lam ≠ 1 := by
    intro e1
    have h8 : δ ≤ ‖lam - 1‖ := h6
    rw [e1, sub_self, norm_zero] at h8; linarith
  have hne := orbit_ne_zero_of_deriv hl0
  obtain ⟨a, ha, hm⟩ := exists_marks_of_stall h1.differentiableAt h2 h3 hne1 hl0 h7
  set σ := finRotate (n + 1) with hσ
  set b : Fin (n + 1) → ℂ := fun i => orbit c i y with hb
  have hyP : orbit c (n + 1) y = y := h3.1
  -- moving along the cycle
  have hmv : ∀ (k : ℕ) (i : Fin (n + 1)), b ((σ ^ k) i) = orbit c k (b i) := by
    intro k i
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hm.step, ih]; rfl
  have hinv : ∀ (k : ℕ) (i l : Fin (n + 1)), orbit c k (b l) = b i → (σ⁻¹ ^ k) i = l := by
    intro k i l e1
    rw [← hmv] at e1
    rw [← hm.inj e1, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
  have hbP : ∀ i, orbit c (n + 1) (b i) = b i := by
    intro i
    show orbit c (n + 1) (orbit c i y) = orbit c i y
    rw [← orbit_add', add_comm, orbit_add', hyP]
  -- the base point
  obtain ⟨o, -, ho⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (n + 1) => ‖deriv (orbit c i) y‖)
    ⟨0, Finset.mem_univ _⟩
  have hdpos : ∀ i, 0 < ‖deriv (orbit c i) y‖ := by
    intro i
    rw [norm_pos_iff, deriv_orbit_eq_prod, Finset.prod_ne_zero_iff]
    intro j _
    refine mul_ne_zero two_ne_zero ?_
    have h8 : orbit c j y = orbit c (j % (n + 1)) y := by
      conv_lhs => rw [← Nat.mod_add_div j (n + 1), orbit_add', orbit_mul_of_fixed hyP]
    rw [h8]; exact hne _ (Nat.mod_lt _ hP)
  have hcomp : ∀ j l, deriv (orbit c (j + l)) y = deriv (orbit c j) (orbit c l y) * deriv (orbit c l) y := by
    intro j l
    have h8 := ((differentiable_orbit c j (orbit c l y)).hasDerivAt.comp y (differentiable_orbit c l y).hasDerivAt)
    rw [← h8.deriv]; congr 1; ext z; exact orbit_add' c z j l
  have hbase : ∀ j ≤ n + 1, ‖deriv (orbit c j) (b ((σ⁻¹ ^ j) o))‖ ≤ 2 := by
    intro j hj
    set l := (σ⁻¹ ^ j) o with hl
    have h8 : orbit c (j + l) y = orbit c o y := by rw [orbit_add']; exact hm.orbit_back o j
    have h9 : (j + l) % (n + 1) = o := by
      refine h3.inj _ (Nat.mod_lt _ hP) _ o.2 ?_
      rw [← h8]
      conv_rhs => rw [← Nat.mod_add_div (j + l) (n + 1), orbit_add', orbit_mul_of_fixed hyP]
    have h10 : ‖deriv (orbit c (j + l)) y‖ ≤ 2 * ‖deriv (orbit c o) y‖ := by
      have h11 := Nat.mod_add_div (j + l) (n + 1)
      rw [h9] at h11
      have h12 : (j + l) / (n + 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hP]; have := l.2; omega
      have hop := hdpos o
      interval_cases h13 : (j + (l : ℕ)) / (n + 1)
      · rw [← h11, mul_zero, add_zero]; linarith
      · rw [← h11, mul_one, hcomp o (n + 1), hyP, norm_mul, mul_comm]
        gcongr
    rw [hcomp, norm_mul] at h10
    have h14 := ho l (Finset.mem_univ _)
    have h15 : ‖deriv (orbit c j) (orbit c l y)‖ * ‖deriv (orbit c l) y‖ ≤ 2 * ‖deriv (orbit c l) y‖ := by
      refine h10.trans ?_; gcongr
    exact le_of_mul_le_mul_right h15 (hdpos l)
  have hstepd : ∀ i : Fin (n + 1), deriv (orbit c (n + 1)) (b i) = lam := fun i => deriv_orbit_step hyP i
  have key := hmain (Fin (n + 1)) (n + 1) c σ a b o (4 * Real.pi * Real.log ‖lam‖) hP (Fintype.card_fin _) hm ha
    (fun i => hinv _ _ _ (hbP i)) (fun k => ?_) (fun i => by rw [hstepd]; exact ⟨hl1.le, hl2, h6⟩) hbase
    (by have := Real.log_nonneg hl1.le; positivity) (loss_le hne hl1.le ha hm)
  · have h8 : Real.log ‖lam‖ ≤ ‖lam‖ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h9 : ‖lam‖ - 1 < κ / (4 * Real.pi) / ((n + 1 : ℕ) : ℝ) ^ e := by
      have h10 : ‖lam‖ < 1 + min (κ / (4 * Real.pi)) 1 / ((n + 1 : ℕ) : ℝ) ^ e := h5
      have h11 : min (κ / (4 * Real.pi)) 1 / ((n + 1 : ℕ) : ℝ) ^ e ≤ κ / (4 * Real.pi) / ((n + 1 : ℕ) : ℝ) ^ e := by
        gcongr; exact min_le_left _ _
      linarith
    have h12 : 4 * Real.pi * Real.log ‖lam‖ ≤ 4 * Real.pi * (κ / (4 * Real.pi) / ((n + 1 : ℕ) : ℝ) ^ e) := by
      gcongr; linarith
    have h13 : 4 * Real.pi * (κ / (4 * Real.pi) / ((n + 1 : ℕ) : ℝ) ^ e) = κ / ((n + 1 : ℕ) : ℝ) ^ e := by field_simp
    linarith
  · by_cases hko : (k : ℕ) ≤ o
    · refine ⟨o - k, by have := o.2; omega, hinv _ _ _ ?_⟩
      show orbit c (o - k) (orbit c k y) = orbit c o y
      rw [← orbit_add', Nat.sub_add_cancel hko]
    · refine ⟨o + (n + 1) - k, by have := k.2; omega, hinv _ _ _ ?_⟩
      show orbit c (o + (n + 1) - k) (orbit c k y) = orbit c o y
      rw [← orbit_add', Nat.sub_add_cancel (by have := k.2; omega), orbit_add', hyP]

end

end Transversality
