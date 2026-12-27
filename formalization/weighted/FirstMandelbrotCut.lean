import PeriodicRayLanding
import CutpointSeparation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The first cut of the Mandelbrot set

Removing the parameter `-3/4` separates the real parameters on its left from those on its right.

1. `landing_stable`: if a periodic ray lands at a repelling point, then for nearby parameters of
   the Mandelbrot set it lands close to that point.
2. `together_locally_constant`: so whether two given periodic rays land together is locally
   constant, except at parameters with a landing point of multiplier one.
3. For the two rays of period two, the only such parameter is `-3/4`.  At `1/4` there is a fixed
   point of multiplier one as well, but the rays do not land there (`third_lands_re`).
4. The two rays land together for real parameters on the left of `-3/4` (`third_together`) and
   apart for those on the right (`third_not_together`).
-/

open Set Filter Topology QuadraticEscape
open scoped ComplexConjugate

namespace RayLanding

open MandelbrotConnected MandelbrotExterior JuliaExterior

section

/-- The ray in the direction `e` lands at `y`. -/
def Lands (c e y : ℂ) : Prop := Tendsto (fun s : ℝ => ray c e s) (𝓝[>] 0) (𝓝 y)

/-- The rays in the directions `e` and `e'` land at one common point. -/
def Together (c e e' : ℂ) : Prop := ∃ y, Lands c e y ∧ Lands c e' y

theorem Lands.unique {c e y y' : ℂ} (h : Lands c e y) (h' : Lands c e y') : y = y' :=
  tendsto_nhds_unique h h'

theorem Lands.escape_eq_zero {c e y : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) (h : Lands c e y) :
    escape c y = 0 := by
  have h1 := ((continuous_escape_right c).tendsto y).comp h
  have h2 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h3 := escape_ray hc he (ζ := s) (by rw [Complex.ofReal_re]; exact hs)
  rw [Complex.ofReal_re] at h3
  exact h3.symm

theorem Lands.fixed {c e y : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {n : ℕ}
    (hper : e ^ 2 ^ n = e) (h : Lands c e y) : orbit c n y = y :=
  cluster_fixed hc he hper h.mapClusterPt

/-- Off the parameters with a fixed point of multiplier one, landing points repel. -/
theorem Lands.repelling {c e y : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n)
    (hper : e ^ 2 ^ n = e) (h : Lands c e y) (h1 : deriv (orbit c n) y ≠ 1) :
    1 < ‖deriv (orbit c n) y‖ := by
  have hf := h.fixed hc he hper
  have h0 := h.escape_eq_zero hc he
  refine lt_of_le_of_ne (one_le_multiplier hc he hper hf h0 h) fun h2 => h1 ?_
  exact multiplier_eq_one hc he hper hf h0 h hn h2.symm

theorem contDiff_orbit (n : ℕ) : ContDiff ℂ 1 fun p : ℂ × ℂ => orbit p.1 n p.2 := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    have h : (fun p : ℂ × ℂ => orbit p.1 (n + 1) p.2) = fun p => orbit p.1 n p.2 ^ 2 + p.1 := rfl
    rw [h]
    exact (ih.pow 2).add contDiff_fst

/-- Near a repelling fixed point the iterates of all nearby parameters expand uniformly. -/
theorem expands {c₀ y₀ : ℂ} {n : ℕ} (hl : 1 < ‖deriv (orbit c₀ n) y₀‖) :
    ∃ q > 1, ∃ r > 0, ∀ c z w : ℂ, ‖c - c₀‖ < r → ‖z - y₀‖ < r → ‖w - y₀‖ < r →
      q * ‖z - w‖ ≤ ‖orbit c n z - orbit c n w‖ := by
  obtain ⟨q, hq1, hq2⟩ := exists_between hl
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
  have hb := (hasStrictFDerivAt_iff_isLittleO.1 hs).def (sub_pos.2 hq2)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨q, hq1, r, hr, fun c z w hc hz hw => ?_⟩
  have h1 := @hb ((c, z), (c, w)) (by
    simp only [dist_eq_norm]
    exact max_lt (max_lt hc hz) (max_lt hc hw))
  simp only [Prod.mk_sub_mk, sub_self] at h1
  rw [hpart] at h1
  simp only [hF] at h1
  have h2 : ‖((0 : ℂ), z - w)‖ = ‖z - w‖ := by simp [Prod.norm_def]
  rw [h2] at h1
  have h3 := norm_sub_le_norm_sub_add_norm_sub ((z - w) * deriv (orbit c₀ n) y₀)
    (orbit c n z - orbit c n w) 0
  simp only [sub_zero] at h3
  rw [norm_sub_rev, norm_mul] at h3
  nlinarith

/-- The ray depends continuously on the parameter, uniformly on compact ranges of heights. -/
theorem ray_uniform {c₀ e : ℂ} (hc₀ : c₀ ∈ bounded) (he : ‖e‖ = 1) {a b : ℝ} (ha : 0 < a)
    {V : Set ℂ} (hV : IsOpen V) (h : ∀ s ∈ Icc a b, ray c₀ e s ∈ V) :
    ∀ᶠ c in 𝓝[bounded] c₀, ∀ s ∈ Icc a b, ray c e s ∈ V := by
  rw [eventually_nhdsWithin_iff]
  have := isCompact_Icc (a := a) (b := b) |>.eventually_forall_of_forall_eventually (x₀ := c₀)
    (P := fun c s => c ∈ bounded → ray c e s ∈ V) ?_
  · filter_upwards [this] with c hc hcb s hs using hc s hs hcb
  · intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have h1 := psi_tendsto hc₀ (one_lt_exp_mul he (ζ := s) (by rw [Complex.ofReal_re]; exact hs0))
    have h2 := h1.eventually (hV.mem_nhds (h s hs))
    rw [eventually_inf_principal] at h2
    have h3 : Tendsto (fun p : ℂ × ℝ => (p.1, Complex.exp (p.2 : ℂ) * e)) (𝓝 (c₀, s))
        (𝓝 (c₀, Complex.exp (s : ℂ) * e)) := by
      have : Continuous fun p : ℂ × ℝ => (p.1, Complex.exp (p.2 : ℂ) * e) := by fun_prop
      exact this.tendsto (c₀, s)
    exact h3.eventually h2

/-- Near a parameter where a periodic ray lands at a repelling point, the low part of the ray stays
close to that point, uniformly in the parameter. -/
theorem landing_uniform {c₀ e y₀ : ℂ} (hc₀ : c₀ ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n)
    (hper : e ^ 2 ^ n = e) (hy₀ : Lands c₀ e y₀) (hl : 1 < ‖deriv (orbit c₀ n) y₀‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x > 0, ∀ᶠ c in 𝓝[bounded] c₀, ∀ s : ℝ, 0 < s → s ≤ x → ‖ray c e s - y₀‖ < ε := by
  have hfix := hy₀.fixed hc₀ he hper
  obtain ⟨q, hq, r₀, hr₀, hexp⟩ := expands hl
  set r := min ε r₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₀; linarith
  have hrr : r < r₀ := by have := min_le_right ε r₀; linarith
  obtain ⟨x', hx'0, hx'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (Filter.Tendsto.eventually hy₀ (Metric.ball_mem_nhds y₀ hr0))
  have hx'0' : (0 : ℝ) < x' := hx'0
  set d : ℝ := 2 ^ n with hd
  have hd1 : 1 < d := one_lt_pow₀ (by norm_num) hn.ne'
  have hd0 : 0 < d := one_pos.trans hd1
  set x := x' / 2 with hx
  have hx0 : 0 < x := by positivity
  have h1 := ray_uniform hc₀ he (a := x / d) (b := x) (div_pos hx0 hd0) Metric.isOpen_ball
    (V := Metric.ball y₀ r) fun s hs =>
      hx' ⟨(div_pos hx0 hd0).trans_le hs.1, hs.2.trans_lt (by rw [hx]; linarith)⟩
  have h2 : ∀ᶠ c in 𝓝[bounded] c₀, ‖orbit c n y₀ - y₀‖ < (q - 1) * r := by
    have hcont : Continuous fun c : ℂ => orbit c n y₀ :=
      (contDiff_orbit n).continuous.comp (by fun_prop : Continuous fun c : ℂ => (c, y₀))
    have := (hcont.tendsto c₀).eventually (Metric.ball_mem_nhds (orbit c₀ n y₀)
      (mul_pos (sub_pos.2 hq) hr0))
    refine (this.filter_mono nhdsWithin_le_nhds).mono fun c hc => ?_
    rwa [hfix, dist_eq_norm] at hc
  have h3 : ∀ᶠ c in 𝓝[bounded] c₀, ‖c - c₀‖ < r₀ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.mem_of_superset (Metric.ball_mem_nhds c₀ hr₀) fun c hc => mem_ball_iff_norm.1 hc)
  refine ⟨x, hx0, ?_⟩
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with c h1 h2 h3 hc
  have hcontr : ∀ s : ℝ, 0 < s → ‖ray c e ((d * s : ℝ) : ℂ) - y₀‖ < r → ‖ray c e s - y₀‖ < r₀ →
      ‖ray c e s - y₀‖ < r := by
    intro s hs k1 k2
    have k3 := hexp c (ray c e s) y₀ h3 k2 (by simpa using hr₀)
    have k4 := ray_periodic hc he hper (ζ := s) (by rw [Complex.ofReal_re]; exact hs)
    have e1 : (2 : ℂ) ^ n * s = ((d * s : ℝ) : ℂ) := by rw [hd]; push_cast; rfl
    rw [k4, e1] at k3
    have k5 := norm_sub_le_norm_sub_add_norm_sub (ray c e ((d * s : ℝ) : ℂ)) y₀ (orbit c n y₀)
    rw [norm_sub_rev y₀] at k5
    nlinarith
  have hcts : ContinuousOn (fun s : ℝ => ‖ray c e s - y₀‖) (Ioi 0) := by
    refine ContinuousOn.norm (ContinuousOn.sub ?_ continuousOn_const)
    exact (ray_differentiableOn hc he).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun t ht => by simpa using ht
  have hall : ∀ k : ℕ, ∀ s ∈ Icc (x / d ^ (k + 1)) x, ‖ray c e s - y₀‖ < r := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have := h1 s (by simpa using hs)
      rwa [Metric.mem_ball, dist_eq_norm] at this
    | succ k ih =>
      have hlo : 0 < x / d ^ (k + 1 + 1) := by positivity
      have hmid : x / d ^ (k + 1) ≤ x := div_le_self hx0.le (one_le_pow₀ hd1.le)
      have hup : ∀ s, x / d ^ (k + 1 + 1) ≤ s → x / d ^ (k + 1) ≤ d * s := by
        intro s hs
        calc x / d ^ (k + 1) = d * (x / d ^ (k + 1 + 1)) := by
                rw [pow_succ d (k + 1)]; field_simp
          _ ≤ _ := by gcongr
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, htr⟩ := hcon
      have htx : t < x / d ^ (k + 1) := by
        by_contra h
        exact absurd (ih t ⟨not_lt.1 h, ht.2⟩) (not_lt.2 htr)
      -- the last height at which the bound fails
      have hint : ∃ u ∈ Icc t (x / d ^ (k + 1)), ‖ray c e u - y₀‖ = r := by
        have hk := ih _ ⟨le_rfl, hmid⟩
        have := intermediate_value_Icc' htx.le (hcts.mono fun u hu =>
          show 0 < u from hlo.trans_le (ht.1.trans hu.1))
        exact this ⟨hk.le, htr⟩
      obtain ⟨u, hu, hur⟩ := hint
      have hu0 : 0 < u := hlo.trans_le (ht.1.trans hu.1)
      have hdu : d * u ≤ x := by
        calc d * u ≤ d * (x / d ^ (k + 1)) := by gcongr; exact hu.2
          _ = x / d ^ k := by rw [pow_succ d k]; field_simp
          _ ≤ x := div_le_self hx0.le (one_le_pow₀ hd1.le)
      have := hcontr u hu0 (ih _ ⟨hup u (ht.1.trans hu.1), hdu⟩) (by rw [hur]; exact hrr)
      exact absurd hur this.ne
  intro s hs0 hsx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hs0 hx0) (inv_lt_one_of_one_lt₀ hd1)
  refine (hall k s ⟨?_, hsx⟩).trans hrε
  rw [inv_pow, lt_div_iff₀ hx0, inv_mul_eq_div] at hk
  refine le_trans ?_ hk.le
  gcongr
  · exact hd1.le
  · omega

/-- **Landing at a repelling point persists**, and the landing point moves continuously. -/
theorem landing_stable {c₀ e y₀ : ℂ} (hc₀ : c₀ ∈ bounded) (he : ‖e‖ = 1) {n : ℕ} (hn : 0 < n)
    (hper : e ^ 2 ^ n = e) (hy₀ : Lands c₀ e y₀) (hl : 1 < ‖deriv (orbit c₀ n) y₀‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[bounded] c₀, ∃ y, ‖y - y₀‖ < ε ∧ Lands c e y := by
  obtain ⟨x, hx0, hx⟩ := landing_uniform hc₀ he hn hper hy₀ hl (half_pos hε)
  filter_upwards [hx, self_mem_nhdsWithin] with c h hc
  obtain ⟨y, -, -, hy⟩ := ray_lands hc he hn hper
  refine ⟨y, lt_of_le_of_lt ?_ (half_lt_self hε), hy⟩
  refine le_of_tendsto ((hy.sub_const y₀).norm) ?_
  filter_upwards [Ioo_mem_nhdsGT hx0] with s hs using (h s hs.1 hs.2.le).le

/-- **The pattern in which periodic rays land together is locally constant** away from the
parameters with a fixed point of multiplier one. -/
theorem together_locally_constant {c₀ e e' : ℂ} (hc₀ : c₀ ∈ bounded) (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) {n : ℕ} (hn : 0 < n) (hper : e ^ 2 ^ n = e) (hper' : e' ^ 2 ^ n = e')
    (h1 : ∀ y, Lands c₀ e y → deriv (orbit c₀ n) y ≠ 1)
    (h1' : ∀ y, Lands c₀ e' y → deriv (orbit c₀ n) y ≠ 1) :
    ∀ᶠ c in 𝓝[bounded] c₀, (Together c e e' ↔ Together c₀ e e') := by
  obtain ⟨y, -, -, hyl⟩ := ray_lands hc₀ he hn hper
  obtain ⟨y', -, -, hyl'⟩ := ray_lands hc₀ he' hn hper'
  have hl := Lands.repelling hc₀ he hn hper hyl (h1 y hyl)
  have hl' := Lands.repelling hc₀ he' hn hper' hyl' (h1' y' hyl')
  obtain ⟨q, hq, r, hr, hexp⟩ := expands hl
  by_cases hyy : y = y'
  · subst hyy
    have h3 : ∀ᶠ c in 𝓝[bounded] c₀, ‖c - c₀‖ < r :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Filter.mem_of_superset (Metric.ball_mem_nhds c₀ hr) fun c hc => mem_ball_iff_norm.1 hc)
    filter_upwards [landing_stable hc₀ he hn hper hyl hl hr,
      landing_stable hc₀ he' hn hper' hyl' hl' hr, h3, self_mem_nhdsWithin]
      with c ⟨z, hz, hzl⟩ ⟨w, hw, hwl⟩ hcr hc
    refine iff_of_true ⟨z, hzl, ?_⟩ ⟨y, hyl, hyl'⟩
    have h4 := hexp c z w hcr hz hw
    rw [hzl.fixed hc he hper, hwl.fixed hc he' hper'] at h4
    have h5 : ‖z - w‖ = 0 := by nlinarith [norm_nonneg (z - w)]
    rw [sub_eq_zero.1 (norm_eq_zero.1 h5)]
    exact hwl
  · have hd : 0 < ‖y - y'‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hyy))
    filter_upwards [landing_stable hc₀ he hn hper hyl hl hd,
      landing_stable hc₀ he' hn hper' hyl' hl' hd] with c ⟨z, hz, hzl⟩ ⟨w, hw, hwl⟩
    refine iff_of_false ?_ ?_
    · rintro ⟨u, hu, hu'⟩
      rw [← hzl.unique hu] at hu'
      rw [hwl.unique hu'] at hw
      have := norm_sub_le_norm_sub_add_norm_sub y z y'
      rw [norm_sub_rev y z] at this
      linarith
    · rintro ⟨u, hu, hu'⟩
      exact hyy ((Lands.unique hyl hu).trans (Lands.unique hyl' hu').symm)

/-- Parameters with a fixed point of the `n`-th iterate of multiplier one. -/
def tangent (n : ℕ) : Set ℂ := {c | ∃ y, orbit c n y = y ∧ deriv (orbit c n) y = 1}

/-- **Every connected set of parameters on which the landing pattern changes contains a
parameter with a fixed point of multiplier one.** -/
theorem tangent_separates {e e' : ℂ} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) {n : ℕ} (hn : 0 < n)
    (hper : e ^ 2 ^ n = e) (hper' : e' ^ 2 ^ n = e') {S : Set ℂ} (hS : IsPreconnected S)
    (hSM : S ⊆ bounded) (hST : Disjoint S (tangent n)) {c c' : ℂ} (hc : c ∈ S) (hc' : c' ∈ S) :
    Together c e e' ↔ Together c' e e' := by
  have h : ∀ c₀ ∈ S, ∀ᶠ c in 𝓝[S] c₀, (Together c e e' ↔ Together c₀ e e') := fun c₀ h₀ =>
    (together_locally_constant (hSM h₀) he he' hn hper hper'
      (fun y hy hd => disjoint_left.1 hST h₀ ⟨y, hy.fixed (hSM h₀) he hper, hd⟩)
      fun y hy hd => disjoint_left.1 hST h₀ ⟨y, hy.fixed (hSM h₀) he' hper', hd⟩).filter_mono (nhdsWithin_mono _ hSM)
  have hloc : IsLocallyConstant fun c : S => Together c e e' := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c₀
    have h1 := h c₀ c₀.2
    rw [nhdsWithin_eq_map_subtype_coe c₀.2, eventually_map] at h1
    exact h1.mono fun c hc => propext hc
  haveI := isPreconnected_iff_preconnectedSpace.1 hS
  exact iff_of_eq (hloc.apply_eq_of_preconnectedSpace ⟨c, hc⟩ ⟨c', hc'⟩)

end

section

/-! ### Symmetry under complex conjugation -/

theorem orbit_conj (c z : ℂ) (n : ℕ) : orbit (conj c) n (conj z) = conj (orbit c n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change orbit (conj c) n (conj z) ^ 2 + conj c = conj (orbit c n z ^ 2 + c)
    rw [ih, map_add, map_pow]

theorem escape_conj (c z : ℂ) : escape (conj c) (conj z) = escape c z := by
  refine tendsto_nhds_unique (escape_tendsto _ _) ((escape_tendsto c z).congr fun n => ?_)
  simp only [approx, logSize, size, orbit_conj, Complex.norm_conj]

theorem conj_mem_bounded {c : ℂ} (hc : c ∈ bounded) : conj c ∈ bounded := by
  change escape (conj c) (conj c) = 0
  rw [escape_conj]; exact hc

theorem conj_mem_basin {c z : ℂ} (hz : z ∈ basin (conj c)) : conj z ∈ basin c := by
  change 0 < escape c (conj z)
  have h := escape_conj (conj c) z
  rw [Complex.conj_conj] at h
  rw [h]; exact hz

theorem phi_conj {c z : ℂ} (hc : c ∈ bounded) (hz : z ∈ basin (conj c)) :
    phi (conj c) z = conj (phi c (conj z)) := by
  have hc' := conj_mem_bounded hc
  have h1 := isExterior_phi hc
  have h2 := isExterior_phi hc'
  set g : ℂ → ℂ := fun z => conj (phi c (conj z)) / phi (conj c) z with hg
  have hne : ∀ z ∈ basin (conj c), phi (conj c) z ≠ 0 := fun z hz => h2.ne_zero hz
  have h3 : ∀ z ∈ basin (conj c), g z = 1 := by
    refine eq_one_of_norm_one ?_ ?_ ?_
    · refine DifferentiableOn.div (fun z hz => ?_) h2.differentiableOn hne
      have h4 := (h1.differentiableOn _ (conj_mem_basin hz)).differentiableAt
        ((isOpen_basin c).mem_nhds (conj_mem_basin hz))
      have h5 := h4.conj_conj
      rw [Complex.conj_conj] at h5
      exact h5.differentiableWithinAt
    · intro z hz
      have h4 := escape_conj (conj c) z
      rw [Complex.conj_conj] at h4
      rw [hg, norm_div, Complex.norm_conj, h1.norm_eq _ (conj_mem_basin hz), h2.norm_eq _ hz, h4,
        div_self (Real.exp_pos _).ne']
    · have h4 : Tendsto (conj : ℂ → ℂ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_norm_cobounded_atTop (E := ℂ)
      have h5 := (Complex.continuous_conj.tendsto 1).comp (h1.tendsto_div.comp h4)
      have h6 := h5.div h2.tendsto_div one_ne_zero
      rw [map_one, div_one] at h6
      refine h6.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      simp only [Function.comp_apply, map_div₀, Complex.conj_conj, hg, Pi.div_apply]
      rw [div_div_div_cancel_right₀ hz0]
  have h4 := h3 z hz
  rw [hg, div_eq_one_iff_eq (hne z hz)] at h4
  exact h4.symm

theorem psi_conj {c w : ℂ} (hc : c ∈ bounded) (hw : 1 < ‖w‖) :
    psi (conj c) (conj w) = conj (psi c w) := by
  have hw' : 1 < ‖conj w‖ := by rwa [Complex.norm_conj]
  have hc' := conj_mem_bounded hc
  have h1 : conj (psi c w) ∈ basin (conj c) := by
    change 0 < escape (conj c) (conj (psi c w))
    rw [escape_conj]; exact psi_mem hc hw
  have h2 := phi_conj hc h1
  rw [Complex.conj_conj, phi_psi hc hw] at h2
  rw [← h2, psi_phi hc' h1]

theorem ray_conj {c e : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    ray (conj c) (conj e) s = conj (ray c e s) := by
  rw [ray, ray, ← psi_conj hc (one_lt_exp_mul he (by rw [Complex.ofReal_re]; exact hs)), map_mul,
    ← Complex.exp_conj, Complex.conj_ofReal]

theorem Lands.conj {c e y : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) (h : Lands c e y) :
    Lands (conj c) (conj e) (conj y) := by
  refine ((Complex.continuous_conj.tendsto y).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (ray_conj hc he hs).symm

/-! ### The rays of period two -/

/-- The direction of angle one third. -/
noncomputable def third : ℂ := Complex.exp (2 * Real.pi / 3 * Complex.I)

theorem third_cube : third ^ 3 = 1 := by
  rw [third, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1; push_cast; ring

theorem norm_third : ‖third‖ = 1 := by
  have : third = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by rw [third]; push_cast; rfl
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem third_period : third ^ 2 ^ 2 = third := by
  calc third ^ 2 ^ 2 = third ^ 3 * third := by ring
    _ = third := by rw [third_cube, one_mul]

theorem third_conj : conj third = third ^ 2 := by
  have h1 : third * conj third = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_third]; norm_num
  have h0 : third ≠ 0 := norm_pos_iff.1 (by rw [norm_third]; exact one_pos)
  apply mul_left_cancel₀ h0
  rw [h1, ← third_cube]; ring

theorem third_ne : third ≠ conj third := by
  rw [third_conj]
  intro h
  have h0 : third ≠ 0 := norm_pos_iff.1 (by rw [norm_third]; exact one_pos)
  have h1 : third = 1 := by
    apply mul_left_cancel₀ h0
    rw [mul_one, ← sq]; exact h.symm
  have h2 : (third).re = Real.cos (2 * Real.pi / 3) := by
    have : third = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
      rw [third]; push_cast; rfl
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [h1, Complex.one_re] at h2
  have hpi := Real.pi_pos
  have h3 : Real.cos (2 * Real.pi / 3) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)
  rw [Real.cos_zero] at h3
  linarith

theorem norm_conj_third : ‖conj third‖ = 1 := by rw [Complex.norm_conj, norm_third]

theorem conj_third_period : (conj third) ^ 2 ^ 2 = conj third := by
  rw [← map_pow, third_period]

/-- For a real parameter, the two rays of period two never land in the right half plane, since
the map would have to exchange the two half planes there and does not. -/
theorem third_lands_re {c y : ℂ} (hc : c ∈ bounded) (hcr : conj c = c)
    (h : Lands c third y) : y.re ≤ 0 := by
  by_contra hy
  have hsym : ∀ s : ℝ, 0 < s → ray c (conj third) s = conj (ray c third s) := fun s hs => by
    have := ray_conj hc norm_third hs
    rwa [hcr] at this
  have hne : ∀ s : ℝ, 0 < s → (ray c third s).im ≠ 0 := by
    intro s hs h0
    have h1 := hsym s hs
    rw [Complex.conj_eq_iff_im.2 h0] at h1
    have h2 := psi_injOn hc (one_lt_exp_mul norm_conj_third (by rw [Complex.ofReal_re]; exact hs))
      (one_lt_exp_mul norm_third (by rw [Complex.ofReal_re]; exact hs)) h1
    exact third_ne (mul_left_cancel₀ (Complex.exp_ne_zero _) h2).symm
  have hcts : ContinuousOn (fun s : ℝ => (ray c third s).im) (Ioi 0) :=
    Complex.continuous_im.comp_continuousOn ((ray_differentiableOn hc norm_third).continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun t ht => by simpa using ht)
  have hsign : ∀ s t : ℝ, 0 < s → 0 < t → 0 < (ray c third s).im * (ray c third t).im := by
    intro s t hs ht
    by_contra hcon
    have h0 : (0 : ℝ) ∈ uIcc (ray c third s).im (ray c third t).im := by
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 (not_lt.1 hcon) with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl h
    have hsub : uIcc s t ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset hs ht
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (hcts.mono hsub) h0
    exact hne u (hsub hu) hu0
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (ray c third s).re :=
    ((Complex.continuous_re.tendsto y).comp h).eventually (lt_mem_nhds (not_le.1 hy))
  obtain ⟨s, h2, hs⟩ := (h1.and self_mem_nhdsWithin).exists
  have hs0 : (0 : ℝ) < s := hs
  have h3 := ray_iterate hc norm_third (ζ := s) (by rw [Complex.ofReal_re]; exact hs0) 1
  have e1 : (2 : ℂ) ^ 1 * s = ((2 * s : ℝ) : ℂ) := by push_cast; ring
  rw [pow_one, ← third_conj, e1, hsym _ (by linarith)] at h3
  have h4 : (ray c third s ^ 2 + c).im = -(ray c third ((2 * s : ℝ) : ℂ)).im := by
    have : orbit c 1 (ray c third s) = ray c third s ^ 2 + c := rfl
    rw [← this, h3, Complex.conj_im]
  have h5 : c.im = 0 := Complex.conj_eq_iff_im.1 hcr
  rw [Complex.add_im, h5, add_zero, sq, Complex.mul_im] at h4
  have h6 := hsign s (2 * s) hs0 (by linarith)
  have h7 := hsign s s hs0 hs0
  have h2' : 0 < (ray c third s).re := h2
  have h8 := mul_pos h2' h7
  have h9 : (ray c third ((2 * s : ℝ) : ℂ)).im =
      -((ray c third s).re * (ray c third s).im + (ray c third s).im * (ray c third s).re) := by
    linarith
  rw [h9] at h6
  nlinarith

theorem deriv_orbit_two (c y : ℂ) : deriv (orbit c 2) y = 4 * y * (y ^ 2 + c) := by
  have h1 : HasDerivAt (fun z : ℂ => (z ^ 2 + c) ^ 2 + c) (2 * (y ^ 2 + c) * (2 * y)) y := by
    have := ((((hasDerivAt_id y).pow 2).add_const c).pow 2).add_const c
    simpa using this
  have h2 : orbit c 2 = fun z : ℂ => (z ^ 2 + c) ^ 2 + c := rfl
  rw [h2, h1.deriv]; ring

theorem orbit_two_fixed {c y : ℂ} (h : orbit c 2 y = y) :
    y ^ 2 + c = y ∨ y ^ 2 + c = -y - 1 := by
  have h2 : (y ^ 2 + c) ^ 2 + c = y := h
  have h3 : (y ^ 2 + c - y) * (y ^ 2 + c - (-y - 1)) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- The only parameters where the rays of period two can land at a point of multiplier one. -/
theorem tangent_two {c y : ℂ} (h : orbit c 2 y = y) (hd : deriv (orbit c 2) y = 1) :
    c = -3 / 4 ∨ (c = 1 / 4 ∧ y = 1 / 2) := by
  rw [deriv_orbit_two] at hd
  rcases orbit_two_fixed h with h1 | h1
  · rw [h1] at hd
    have h2 : (y - 1 / 2) * (y + 1 / 2) = 0 := by linear_combination hd / 4
    rcases mul_eq_zero.1 h2 with h3 | h3
    · right
      have h4 : y = 1 / 2 := sub_eq_zero.1 h3
      refine ⟨?_, h4⟩
      rw [h4] at h1; linear_combination h1
    · left
      have h4 : y = -1 / 2 := by linear_combination h3
      rw [h4] at h1; linear_combination h1
  · left
    rw [h1] at hd
    have h2 : (y + 1 / 2) ^ 2 = 0 := by linear_combination -hd / 4
    have h4 : y = -1 / 2 := by linear_combination pow_eq_zero_iff two_ne_zero |>.1 h2
    rw [h4] at h1; linear_combination h1

theorem conj_quarter : conj (1 / 4 : ℂ) = 1 / 4 := by
  rw [map_div₀, map_one, Complex.conj_ofNat]

/-- Whether the two rays of period two land together is locally constant away from `-3/4`. -/
theorem third_locally_constant {c₀ : ℂ} (hc₀ : c₀ ∈ bounded) (hne : c₀ ≠ -3 / 4) :
    ∀ᶠ c in 𝓝[bounded] c₀,
      (Together c third (conj third) ↔ Together c₀ third (conj third)) := by
  refine together_locally_constant hc₀ norm_third norm_conj_third two_pos third_period
    conj_third_period (fun y hy hd => ?_) fun y hy hd => ?_
  · rcases tangent_two (hy.fixed hc₀ norm_third third_period) hd with h | ⟨h, h'⟩
    · exact hne h
    · have := third_lands_re hc₀ (by rw [h, conj_quarter]) hy
      rw [h'] at this; norm_num at this
  · rcases tangent_two (hy.fixed hc₀ norm_conj_third conj_third_period) hd with h | ⟨h, h'⟩
    · exact hne h
    · have h1 := hy.conj hc₀ norm_conj_third
      have h2 : conj c₀ = c₀ := by rw [h, conj_quarter]
      rw [Complex.conj_conj, h2] at h1
      have := third_lands_re hc₀ h2 h1
      rw [h', Complex.conj_re] at this; norm_num at this

/-- Real parameters to the left of `-3/4`: the two rays land together. -/
theorem third_together {x : ℝ} (hx : (x : ℂ) ∈ bounded) (h : x < -3 / 4) :
    Together x third (conj third) := by
  obtain ⟨y, hy, -, hyl⟩ := ray_lands hx norm_third two_pos third_period
  have h1 := Lands.conj hx norm_third hyl
  rw [Complex.conj_ofReal] at h1
  suffices h2 : conj y = y by rw [h2] at h1; exact ⟨y, hyl, h1⟩
  rw [Complex.conj_eq_iff_im]
  by_contra him
  rcases orbit_two_fixed hy with h2 | h2
  · have h3 := congrArg Complex.im h2
    have h4 := congrArg Complex.re h2
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re] at h3 h4
    have h5 : y.re = 1 / 2 := by
      apply mul_right_cancel₀ him; linarith
    rw [h5] at h4
    nlinarith [sq_nonneg y.im]
  · have h3 := congrArg Complex.im h2
    have h4 := congrArg Complex.re h2
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.sub_im, Complex.neg_im, Complex.one_im,
      Complex.sub_re, Complex.neg_re, Complex.one_re] at h3 h4
    have h5 : y.re = -1 / 2 := by
      apply mul_right_cancel₀ him; linarith
    rw [h5] at h4
    nlinarith [sq_nonneg y.im]

/-- Real parameters to the right of `-3/4`: the two rays land at different points. -/
theorem third_not_together {x : ℝ} (hx : (x : ℂ) ∈ bounded) (h : -3 / 4 < x) :
    ¬Together x third (conj third) := by
  rintro ⟨y, hy, hy'⟩
  have h1 := Lands.conj hx norm_third hy
  rw [Complex.conj_ofReal] at h1
  have him : y.im = 0 := Complex.conj_eq_iff_im.1 (h1.unique hy')
  have hre := third_lands_re hx (Complex.conj_ofReal x) hy
  have hfix := hy.fixed hx norm_third third_period
  have hmul := one_le_multiplier hx norm_third third_period hfix
    (hy.escape_eq_zero hx norm_third) hy
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = y := ⟨y.re, by apply Complex.ext <;> simp [him]⟩
  rw [Complex.ofReal_re] at hre
  rcases orbit_two_fixed hfix with h2 | h2
  · rw [deriv_orbit_two, h2] at hmul
    have h3 : t ^ 2 + x = t := by exact_mod_cast h2
    have h4 : ‖(4 * (t : ℂ) * t)‖ = 4 * t ^ 2 := by
      have : (4 * (t : ℂ) * t) = ((4 * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h4] at hmul
    nlinarith
  · have h3 : t ^ 2 + x = -t - 1 := by exact_mod_cast h2
    nlinarith [sq_nonneg (t + 1 / 2)]

/-- **The first cut.** Removing the parameter `-3/4` separates every real parameter of the
Mandelbrot set to its left from every real parameter to its right. -/
theorem cutFrom_three_quarters {x x' : QuadraticTwinMLC.mandelbrot} {t t' : ℝ}
    (hx : (x : ℂ) = t) (hx' : (x' : ℂ) = t') (ht : t < -3 / 4) (ht' : -3 / 4 < t') :
    CutpointSeparation.CutFrom x x' := by
  have hM : ∀ z : QuadraticTwinMLC.mandelbrot, (z : ℂ) ∈ bounded := fun z =>
    (Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape z).1 z.2
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  have hpM : (-3 / 4 : ℂ) ∈ QuadraticTwinMLC.mandelbrot := by
    refine ⟨1, fun n => ?_⟩
    have h : ∃ r : ℝ, orbit (-3 / 4 : ℂ) n 0 = r ∧ -3 / 4 ≤ r ∧ r ≤ 0 := by
      induction n with
      | zero => exact ⟨0, by simp [orbit], by norm_num, le_rfl⟩
      | succ n ih =>
        obtain ⟨r, h1, h2, h3⟩ := ih
        refine ⟨r ^ 2 - 3 / 4, ?_, by nlinarith, by nlinarith⟩
        change orbit (-3 / 4 : ℂ) n 0 ^ 2 + -3 / 4 = _
        rw [h1]; push_cast; ring
    obtain ⟨r, h1, h2, h3⟩ := h
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  set p : QuadraticTwinMLC.mandelbrot := ⟨-3 / 4, hpM⟩ with hp
  have hloc : ∀ z : QuadraticTwinMLC.mandelbrot, z ≠ p → ∀ᶠ w : QuadraticTwinMLC.mandelbrot in 𝓝 z,
      w ≠ p ∧ (Together w third (conj third) ↔ Together z third (conj third)) := by
    intro z hz
    have h1 : (z : ℂ) ≠ -3 / 4 := fun h => hz (Subtype.ext h)
    have h2 := third_locally_constant (hM z) h1
    rw [← hEq, nhdsWithin_eq_map_subtype_coe z.2, eventually_map] at h2
    exact Filter.Eventually.and (isOpen_ne.mem_nhds hz) h2
  have hne : ∀ {z : QuadraticTwinMLC.mandelbrot} {s : ℝ}, (z : ℂ) = s → s ≠ -3 / 4 → z ≠ p := by
    intro z s hz hs h
    apply hs
    have h1 : (s : ℂ) = -3 / 4 := by rw [← hz, h]
    exact_mod_cast h1
  refine ⟨p, (hne hx ht.ne).symm, (hne hx' ht'.ne').symm,
    {z | z ≠ p ∧ Together z third (conj third)}, {z | z ≠ p ∧ ¬Together z third (conj third)},
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [hloc z hz.1] with w hw using ⟨hw.1, hw.2.2 hz.2⟩
  · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [hloc z hz.1] with w hw using ⟨hw.1, fun h => hz.2 (hw.2.1 h)⟩
  · exact disjoint_left.2 fun z h h' => h'.2 h.2
  · ext z
    by_cases h : Together z third (conj third) <;> simp [h]
  · refine ⟨hne hx ht.ne, ?_⟩
    rw [hx]
    exact third_together (by rw [← hx]; exact hM x) ht
  · refine ⟨hne hx' ht'.ne', ?_⟩
    rw [hx']
    exact third_not_together (by rw [← hx']; exact hM x') ht'

end

end RayLanding
