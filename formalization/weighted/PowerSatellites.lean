import MultiplierMargin

/-!
# Satellite copies shrink when the ratios grow like a power of the period

1. `nearly_constant_uniform`: a bounded holomorphic function on a disc of radius `ρ` around a point of
   the unit circle is nearly constant near that point, if it maps the part inside the unit disc to a
   small area.  How small the area must be does not depend on `ρ`.
2. `shrink_of_marginAt`: so the size of the disc in which the multiplier does not stall may depend on
   the period.
3. `shrinking_connected_nhds_of_powerSatellite`: with `marginAt_power`, small connected neighborhoods
   at parameters with infinitely many satellite steps of ratio at least `C * P ^ e`.
-/

open Set Filter Topology QuadraticEscape MeasureTheory Metric
namespace Transversality
open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites AttractingParameters
open ComponentEdges

/-- **A bounded holomorphic function on a disc around a point of the unit circle is nearly constant
near that point, if it maps the part inside the unit disc to a small area.**  No injectivity is
needed. -/
theorem nearly_constant_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball ξ ρ) →
      (∀ z ∈ ball ξ ρ, ‖ψ z‖ ≤ 4) → volume (ψ '' (ball ξ ρ ∩ ball 0 1)) < ENNReal.ofReal κ →
      ∀ w ∈ ball ξ (ρ / 16), ∀ w' ∈ ball ξ (ρ / 16), ‖ψ w - ψ w'‖ ≤ ε := by
  set θ := Real.log 2 / Real.log 10 with hθdef
  have hθ : 0 < θ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  obtain ⟨η, hη, hη1, hηε, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 2 ∧ η ^ θ * 8 ≤ ε / 2 := by
    have h1 : Tendsto (fun η : ℝ => η ^ θ * 8) (𝓝[>] 0) (𝓝 (0 ^ θ * 8)) :=
      ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.mul_const 8).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hθ.ne', zero_mul] at h1
    have h2 := h1.eventually (ge_mem_nhds (half_pos hε))
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
    have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ ε / 2 := nhdsWithin_le_nhds (ge_mem_nhds (half_pos hε))
    obtain ⟨η, k1, k2, k3, k4⟩ := (h2.and (h3.and (h4.and self_mem_nhdsWithin))).exists
    exact ⟨η, k4, k2, k3, k1⟩
  refine ⟨Real.pi * η ^ 4 / 65536, by have := Real.pi_pos; positivity,
    fun ρ hρ hρ1 ξ hξ ψ hd hb hv => ?_⟩
  set l := Real.log (ρ / 16)
  set u := Real.log (5 * ρ / 8)
  have hlu : l < u := Real.log_lt_log (by linarith) (by linarith)
  set m := Real.log (5 * ρ / 16)
  have hmu : m < u := Real.log_lt_log (by linarith) (by linarith)
  have hθe : θ = (u - m) / (u - l) := by
    have h1 : u - m = Real.log 2 := by
      simp only [u, m]; rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp; norm_num
    have h2 : u - l = Real.log 10 := by
      simp only [u, l]; rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp; norm_num
    rw [h1, h2]
  set a := ((1 - ρ / 4 : ℝ) : ℂ) * ξ
  have hanorm : ‖a‖ = 1 - ρ / 4 := by
    rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have haξ : ‖a - ξ‖ = ρ / 4 := by
    have : a - ξ = ((-(ρ / 4) : ℝ) : ℂ) * ξ := by simp only [a]; push_cast; ring
    rw [this, norm_mul, hξ, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
  have hin : ∀ x, x ≤ 3 * ρ / 4 → ball a x ⊆ ball ξ ρ := fun x hx z hz => by
    rw [mem_ball, dist_eq_norm] at *
    have := norm_sub_le_norm_sub_add_norm_sub z a ξ
    linarith
  -- the function is small near `a`
  have hsmall : ∀ z ∈ closedBall a (ρ / 16), ‖ψ z - ψ a‖ ≤ η := by
    have hder : ∀ z ∈ closedBall a (ρ / 16), ‖deriv ψ z‖ ≤ 16 * η / ρ := by
      intro z hz
      have h1 : ball z (ρ / 16) ⊆ ball ξ ρ ∩ ball 0 1 := fun w hw => by
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_closedBall, dist_eq_norm] at hz
        have h2 := norm_sub_le_norm_sub_add_norm_sub w z a
        refine ⟨hin (3 * ρ / 4) le_rfl (by rw [mem_ball, dist_eq_norm]; linarith), ?_⟩
        rw [mem_ball_zero_iff]
        have := norm_sub_norm_le w a
        linarith
      exact deriv_le_of_area (by linarith) (by positivity) (hd.mono fun w hw => (h1 hw).1)
        (fun w hw => hb w (h1 hw).1) ((measure_mono (image_mono h1)).trans_lt (hv.trans_le (le_of_eq (by
          congr 1; field_simp))))
    intro z hz
    have h1 := (convex_closedBall a (ρ / 16)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hd.differentiableAt (isOpen_ball.mem_nhds
        (hin (3 * ρ / 4) le_rfl (closedBall_subset_ball (by linarith) hw)))) hder
      (mem_closedBall_self (by linarith)) hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine h1.trans ?_
    calc 16 * η / ρ * ‖z - a‖ ≤ 16 * η / ρ * (ρ / 16) := by gcongr
      _ = η := by field_simp
  have hbig : ∀ z ∈ ball a (3 * ρ / 4), ‖ψ z - ψ a‖ ≤ 8 := fun z hz => by
    have h1 := hb z (hin _ le_rfl hz)
    have h2 := hb a (hin _ le_rfl (mem_ball_self (by linarith)))
    linarith [norm_sub_le (ψ z) (ψ a)]
  have key : ∀ w ∈ ball ξ (ρ / 16), ‖ψ w - ψ a‖ ≤ ε / 2 := by
    intro w hw
    have hwa : ‖w - a‖ < 5 * ρ / 16 := by
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_sub_le_norm_sub_add_norm_sub w ξ a
      rw [norm_sub_rev ξ a, haξ] at this
      linarith
    rcases le_or_gt ‖w - a‖ (ρ / 16) with h | h
    · exact (hsmall w (by rwa [mem_closedBall, dist_eq_norm])).trans hηε
    have hw0 : w - a ≠ 0 := norm_pos_iff.1 ((by linarith : 0 < ρ / 16).trans h)
    set f : ℂ → ℂ := fun s => ψ (a + Complex.exp s) - ψ a
    have hexp : ∀ s : ℂ, s.re ≤ u → a + Complex.exp s ∈ ball a (3 * ρ / 4) := fun s hs => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      calc Real.exp s.re ≤ Real.exp u := Real.exp_le_exp.2 hs
        _ = 5 * ρ / 8 := Real.exp_log (by linarith)
        _ < _ := by linarith
    have hfd : ∀ s : ℂ, s.re ≤ u → DifferentiableAt ℂ f s := fun s hs => by
      have h1 := hd.differentiableAt (isOpen_ball.mem_nhds (hin _ le_rfl (hexp s hs)))
      exact (h1.comp s (by fun_prop)).sub_const _
    have hs0 : a + Complex.exp (Complex.log (w - a)) = w := by
      rw [Complex.exp_log hw0]; ring
    have hre : (Complex.log (w - a)).re = Real.log ‖w - a‖ := Complex.log_re _
    have hl1 : l ≤ Real.log ‖w - a‖ := Real.log_le_log (by linarith) h.le
    have hl2 : Real.log ‖w - a‖ ≤ m := Real.log_le_log (by linarith) hwa.le
    have h1 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := f)
      (z := Complex.log (w - a)) (a := η) (b := 8) hlu
      (by
        show (Complex.log (w - a)).re ∈ Icc l u
        rw [hre]; exact ⟨hl1, by linarith⟩)
      (by
        refine DifferentiableOn.diffContOnCl fun s hs => (hfd s ?_).differentiableWithinAt
        have : closure (Complex.re ⁻¹' Ioo l u) ⊆ Complex.re ⁻¹' Icc l u :=
          closure_minimal (preimage_mono Ioo_subset_Icc_self)
            (isClosed_Icc.preimage Complex.continuous_re)
        exact (this hs).2)
      (by
        refine ⟨8, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact hbig _ (hexp s hs.2))
      (fun s hs => by
        refine hsmall _ ?_
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp,
          show s.re = l from hs, Real.exp_log (by linarith)])
      (fun s hs => hbig _ (hexp s (le_of_eq hs)))
    rw [hre] at h1
    have h2 : f (Complex.log (w - a)) = ψ w - ψ a := by simp only [f, hs0]
    rw [h2] at h1
    set T := (Real.log ‖w - a‖ - l) / (u - l)
    have hul : 0 < u - l := by linarith
    have hT1 : T ≤ 1 := by rw [div_le_one hul]; linarith
    have hT : θ ≤ 1 - T := by
      have : 1 - T = (u - Real.log ‖w - a‖) / (u - l) := by simp only [T]; field_simp; ring
      rw [this, hθe]; exact div_le_div_of_nonneg_right (by linarith) hul.le
    calc _ ≤ η ^ (1 - T) * (8 : ℝ) ^ T := h1
      _ ≤ η ^ θ * (8 : ℝ) ^ (1 : ℝ) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hη hη1 hT)
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hT1) (by positivity) (by positivity)
      _ ≤ ε / 2 := by rw [Real.rpow_one]; exact hηθ
  intro w hw w' hw'
  have h1 := key w hw
  have h2 := key w' hw'
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ψ w) (ψ a) (ψ w')
  rw [norm_sub_rev (ψ a)] at h3
  linarith

theorem MarginAt.noStall {δ ρ : ℝ} (hδ : 0 < δ) {P : ℕ} (h : MarginAt δ ρ P) (hP : 0 < P) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hfar : δ + ρ ≤ ‖ξ - 1‖) : NoStall P ξ ρ := by
  intro c ζ d h1 h2 h3 h4 h5
  have k1 : ‖mult P (c, ζ c)‖ < 1 + ρ := by
    have := norm_sub_norm_le (mult P (c, ζ c)) ξ; linarith
  have k2 : δ ≤ ‖mult P (c, ζ c) - 1‖ := by
    have h7 := norm_sub_le_norm_sub_add_norm_sub ξ (mult P (c, ζ c)) 1
    rw [norm_sub_rev ξ (mult P (c, ζ c))] at h7; linarith
  rcases le_or_gt ‖mult P (c, ζ c)‖ 1 with h6 | h6
  · refine multiplier_transverse_closed hP h1 h2 h3.2 h6 (fun e => ?_) h5
    have : mult P (c, ζ c) = 1 := e
    rw [this, sub_self, norm_zero] at k2; linarith
  · exact h c ζ d h1 h2 h3 h6 k1 k2 h5

/-- **Shrinking.**  For large periods `P`, a connected set of cycles of exact period `P` with
multipliers in a small disc around a point of the unit circle has parameters that are close to each
other.  The size of the disc may depend on the period. -/
theorem shrink_of_marginAt {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ P ≥ N, 0 < P →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → MarginAt δ ρ P → ∀ ξ : ℂ, ‖ξ‖ = 1 → δ + ρ ≤ ‖ξ - 1‖ →
      ∀ S : Set (ℂ × ℂ), IsConnected S →
      (∀ v ∈ S, Exact P v.1 v.2 ∧ mult P v ∈ Metric.ball ξ (ρ / 16)) →
      ∀ v ∈ S, ∀ v' ∈ S, ‖v.1 - v'.1‖ ≤ ε := by
  obtain ⟨κ, hκ, hsmall⟩ := nearly_constant_uniform hε
  obtain ⟨N, hN⟩ := (finite_large_attrExact hκ).bddAbove
  refine ⟨N + 1, fun P hPN hP ρ hρ hρ1 h ξ hξ hfar S hS hex c hc c' hc' => ?_⟩
  have hsub : Metric.ball ξ (ρ / 16) ⊆ Metric.ball ξ ρ := Metric.ball_subset_ball (by linarith)
  obtain ⟨ψ, η, d1, d2, d3⟩ := (h.noStall hδ hP hξ hfar).exists_chart hP (by linarith)
    (by linarith) hS fun c hc => ⟨(hex c hc).1, hsub (hex c hc).2⟩
  have := hsmall ρ hρ hρ1 ξ hξ ψ d1 (fun v hv => ?_) ?_ _ (hex c hc).2 _ (hex c' hc').2
  · rwa [d3 c hc, d3 c' hc'] at this
  · refine norm_le_four hP (d2 v hv).1.1 ?_
    rw [show deriv (orbit (ψ v) P) (η v) = v from (d2 v hv).2]
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have := norm_sub_norm_le v ξ
    linarith
  · refine (measure_mono ?_).trans_lt (not_le.1 fun hle => ?_ : volume (AttrExact P) < _)
    · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
      exact mem_attrExact hP (d2 v hv).1 (by
        rw [show deriv (orbit (ψ v) P) (η v) = v from (d2 v hv).2]
        exact mem_ball_zero_iff.1 hv1)
    · have := hN hle
      omega

/-- `c` has satellite steps of ratio at least `C * P ^ e`, where `P` is the period before the step,
for arbitrarily large `P`, with multipliers that stay away from one: a repelling cycle of exact period
`P` that is attached to a root of unity of order at least `C * P ^ e`. -/
def PowerSatellite (δ C : ℝ) (e : ℕ) (c : ℂ) : Prop :=
  ∀ N : ℕ, ∃ (P q : ℕ) (ω y : ℂ), N ≤ P ∧ 0 < P ∧ Exact P c y ∧ 1 < ‖deriv (orbit c P) y‖ ∧
    Rooted P q c y ω ∧ δ ≤ ‖ω - 1‖ ∧ C * P ^ e ≤ orderOf ω

/-- **Satellite copies shrink when the ratios grow like a fixed power of the period.**  For every
`δ > 0` there are `C` and `e` such that the Mandelbrot set has small connected neighborhoods at every
parameter with infinitely many satellite steps whose ratio is at least `C * P ^ e` and whose angle
stays away from zero by `δ`.  Nothing is assumed. -/
theorem shrinking_connected_nhds_of_powerSatellite {δ : ℝ} (hδ : 0 < δ) : ∃ (C : ℝ) (e : ℕ),
    ∀ c : QuadraticTwinMLC.mandelbrot, PowerSatellite δ C e c →
      ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot, (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
        (𝓝 c).HasAntitoneBasis N ∧ Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  obtain ⟨κ, e, hκ, hκ1, hmargin⟩ := marginAt_power (half_pos hδ)
  set κ' := min κ (δ / 2) with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ (half_pos hδ)
  refine ⟨200 / κ', e + 1, fun c hc => ?_⟩
  refine CutpointSeparation.exists_shrinking_connected_nhds fun W hW => ?_
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨N, hN⟩ := shrink_of_marginAt (half_pos hδ) (half_pos hε)
  obtain ⟨P, q, ω, y, hNP, hP, hex, hl, hq, hfar, hbig⟩ := hc N
  have hcb := mem_bounded c
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPe : (1 : ℝ) ≤ (P : ℝ) ^ e := one_le_pow₀ hP1
  set ρ := κ' / P ^ e with hρdef
  have hρ : 0 < ρ := by positivity
  have hρκ : ρ ≤ κ' := div_le_self hκ'0.le hPe
  have hρ1 : ρ ≤ 1 := hρκ.trans ((min_le_left _ _).trans hκ1)
  have hbig' : 200 / ρ * P ≤ orderOf ω := by
    refine le_trans (le_of_eq ?_) hbig
    rw [hρdef]; field_simp; ring
  have hU : MarginAt (δ / 2) ρ P := by
    intro c ζ d h1 h2 h3 h4 h5 h6 h7
    refine hmargin P hP c ζ d h1 h2 h3 h4 (h5.trans_le ?_) h6 h7
    have : ρ ≤ κ / P ^ e := by rw [hρdef]; gcongr; exact min_le_left _ _
    linarith
  have hfar' : δ / 2 + ρ ≤ ‖ω - 1‖ := by
    have : κ' ≤ δ / 2 := min_le_right _ _
    linarith
  have hq0 : (0 : ℝ) < orderOf ω := lt_of_lt_of_le (by positivity) hbig'
  have hrb : (12 * P / orderOf ω : ℝ) < ρ / 16 := by
    rw [div_lt_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_right hbig' hρ.le
    have h2 : 200 / ρ * P * ρ = 200 * P := by field_simp
    rw [h2] at h1; linarith
  have h24 : 24 * P ≤ orderOf ω := by
    have h1 : (24 : ℝ) ≤ 200 / ρ := by rw [le_div_iff₀ hρ]; linarith
    have : (24 * P : ℝ) ≤ orderOf ω := (mul_le_mul_of_nonneg_right h1 hP0.le).trans hbig'
    exact_mod_cast this
  have hω : ‖ω‖ = 1 := by
    obtain ⟨h1, h2, -⟩ := hq.near hcb hP hex.1
    exact Complex.norm_eq_one_of_pow_eq_one h2 h1.ne'
  obtain ⟨S, hvS, hS, hSex, hSn⟩ := attachedCurve.exists_connected hP hω h24
    (by linarith) (v := ((c : ℂ), y)) ⟨hcb, hex, hl, q, hq⟩
  have hdiam := hN P hNP hP ρ hρ hρ1 hU ω hω hfar' S hS fun x hx => ⟨(hSex x hx).2.1, by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hSex x hx).2.2.trans_lt hrb⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' (Prod.fst '' S) : Set QuadraticTwinMLC.mandelbrot) =
      Prod.fst '' S := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    rw [hEq]; exact (hSex x hx).1
  have hconn : IsConnected (Subtype.val ⁻¹' (Prod.fst '' S) : Set QuadraticTwinMLC.mandelbrot) := by
    refine ⟨⟨c, (c, y), hvS, rfl⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact hS.isPreconnected.image _ continuous_fst.continuousOn
  refine ⟨Subtype.val ⁻¹' (Prod.fst '' S), ?_, hconn, ?_⟩
  · rw [← hEq, nhdsWithin_eq_map_subtype_coe c.2, eventually_map] at hSn
    exact hSn
  · rintro x ⟨v, hv, hvx⟩
    refine hεW ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, ← hvx]
    have := hdiam v hv _ hvS
    linarith

end Transversality
