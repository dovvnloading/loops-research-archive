import MandelbrotRays

/-!
# The exterior map of a filled Julia set, and its dependence on the parameter

For a parameter `c` of the Mandelbrot set, the points that escape under `z ↦ z ^ 2 + c` are mapped
conformally onto the outside of the unit disc by a map `phi c` that turns `z ^ 2 + c` into
squaring and has modulus `exp (escape c z)`.

1. `exists_isExterior`: the map is a limit of `2 ^ n`-th roots of the iterates.  The roots exist
   because no iterate vanishes on the basin when the critical orbit is bounded, and because the
   basin is swept out by level sets on which loops contract to infinity.
2. `IsExterior.bijOn`: it is a bijection onto the outside of the disc.  Injectivity and
   surjectivity are known near infinity and are pulled back along the iterates.
3. `psi c` is the inverse, with `psi c (w ^ 2) = psi c w ^ 2 + c` (`psi_sq`).
4. `psi_tendsto`: the inverse is jointly continuous in the parameter and the point.
-/

open Set Filter Topology QuadraticEscape

namespace JuliaExterior

open MandelbrotConnected MandelbrotExterior

section

/-- Points that escape under `z ↦ z ^ 2 + c`. -/
def basin (c : ℂ) : Set ℂ := {z | 0 < escape c z}

theorem isOpen_level (c : ℂ) (s : ℝ) : IsOpen {z | s < escape c z} :=
  isOpen_lt continuous_const (continuous_escape_right c)

theorem isOpen_basin (c : ℂ) : IsOpen (basin c) := isOpen_level c 0

theorem escape_critical_zero {c : ℂ} (h : parameterEscape c = 0) : escape c 0 = 0 := by
  have := parameterEscape_critical c
  linarith

/-- Outside the disc of radius three the orbit grows like the squaring map. -/
theorem norm_orbit_lower {c z : ℂ} (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) (n : ℕ) :
    (2 / 3 * ‖z‖) ^ 2 ^ n ≤ 2 / 3 * ‖orbit c n z‖ ∧ ‖z‖ ≤ ‖orbit c n z‖ := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    set q := ‖orbit c n z‖ with hq
    have h3 : q ^ 2 - ‖c‖ ≤ ‖orbit c (n + 1) z‖ := by
      have h := norm_sub_le (orbit c n z ^ 2 + c) c
      rw [add_sub_cancel_right, norm_pow] at h
      change q ^ 2 - ‖c‖ ≤ ‖orbit c n z ^ 2 + c‖
      linarith
    have h4 : 2 / 3 * q ^ 2 ≤ ‖orbit c (n + 1) z‖ := by nlinarith
    refine ⟨?_, by nlinarith⟩
    calc (2 / 3 * ‖z‖) ^ 2 ^ (n + 1) = ((2 / 3 * ‖z‖) ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (2 / 3 * q) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ _ := by nlinarith

theorem log_le_escape {c z : ℂ} (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) :
    Real.log (2 / 3 * ‖z‖) ≤ escape c z := by
  refine ge_of_tendsto (escape_tendsto c z) (Eventually.of_forall fun n => ?_)
  obtain ⟨h1, h2⟩ := norm_orbit_lower hc hz n
  have h3 : (2 / 3 * ‖z‖) ^ 2 ^ n ≤ size (orbit c n z) :=
    (h1.trans (by linarith [norm_nonneg (orbit c n z)])).trans (norm_le_size _)
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : weight n * (2 : ℝ) ^ n = 1 := by
    rw [weight, ← mul_pow]; norm_num
  have h6 := mul_le_mul_of_nonneg_left h4 (weight_pos n).le
  push_cast at h6
  rw [← mul_assoc, h5, one_mul] at h6
  exact h6

theorem escape_pos_of_far {c z : ℂ} (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) : 0 < escape c z :=
  (Real.log_pos (by linarith)).trans_le (log_le_escape hc hz)

theorem norm_le_three {c z : ℂ} (hc : ‖c‖ ≤ 3) (hz : escape c z = 0) : ‖z‖ ≤ 3 := by
  by_contra h
  exact (escape_pos_of_far hc (not_le.1 h).le).ne' hz

theorem tendsto_escape {c : ℂ} (hc : ‖c‖ ≤ 3) :
    Tendsto (escape c) (Bornology.cobounded ℂ) atTop := by
  have h1 : Tendsto (fun z : ℂ => Real.log (2 / 3 * ‖z‖)) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz
  exact log_le_escape hc hz

theorem eventually_level {c : ℂ} (hc : ‖c‖ ≤ 3) (s : ℝ) :
    ∀ᶠ z in Bornology.cobounded ℂ, s < escape c z :=
  (tendsto_escape hc).eventually_gt_atTop s

theorem differentiable_orbit (c : ℂ) (n : ℕ) : Differentiable ℂ (orbit c n) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih => exact (ih.pow 2).add_const c

/-- Every point of `Ω` is joined to infinity inside `Ω`. -/
def ReachesInfinity (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, ∀ ρ : ℝ, ∃ T : Set ℂ, IsPreconnected T ∧ z ∈ T ∧ T ⊆ Ω ∧ ∃ w ∈ T, ρ ≤ ‖w‖

theorem reaches_level (c : ℂ) {s : ℝ} (hs : 0 ≤ s) : ReachesInfinity {z | s < escape c z} := by
  intro z hz ρ
  obtain ⟨T, -, h2, h3, h4, h5⟩ := exists_escape_path hs hz ρ
  exact ⟨T, h2, h3, h4, h5⟩

theorem reaches_far (r : ℝ) (hr : 0 < r) : ReachesInfinity {z : ℂ | r ≤ ‖z‖} := by
  intro z hz ρ
  have hz' : r ≤ ‖z‖ := hz
  have hz0 : 0 < ‖z‖ := hr.trans_le hz'
  refine ⟨(fun t : ℝ => (t : ℂ) * z) '' Ici 1, isPreconnected_Ici.image _ (by fun_prop),
    ⟨1, mem_Ici.2 le_rfl, by simp⟩, ?_, ((max 1 (ρ / ‖z‖) : ℝ) : ℂ) * z,
    mem_image_of_mem _ (mem_Ici.2 (le_max_left _ _)), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : 1 ≤ t := ht
    change r ≤ ‖(t : ℂ) * z‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ρ = ρ / ‖z‖ * ‖z‖ := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- A continuous function on `Ω` with values in `2πiℤ` that tends to zero at infinity
vanishes. -/
theorem eq_zero_of_log {Ω : Set ℂ} (hΩ : ReachesInfinity Ω) {e : ℂ → ℂ} (he : ContinuousOn e Ω)
    (h1 : ∀ z ∈ Ω, Complex.exp (e z) = 1) (h0 : Tendsto e (Bornology.cobounded ℂ) (𝓝 0)) :
    ∀ z ∈ Ω, e z = 0 := by
  intro z hz
  have hev : ∀ᶠ x in Bornology.cobounded ℂ, ‖e x‖ < 2 * Real.pi := by
    have := h0.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 hev
  obtain ⟨T, hT, hzT, hTΩ, w, hwT, hw⟩ := hΩ z hz ρ
  rw [eq_of_exp_eq_one hT (he.mono hTΩ) (fun y hy => h1 y (hTΩ hy)) hzT hwT]
  exact eq_zero_of_exp_eq_one (h1 w (hTΩ hwT)) (hρ _ hw w rfl)

section Log

variable {c : ℂ} (hc : ‖c‖ ≤ 3) (h0 : escape c 0 = 0)
include h0

theorem ne_zero_of_basin {z : ℂ} (h : 0 < escape c z) : z ≠ 0 := by
  rintro rfl; linarith

theorem orbit_ne_zero {z : ℂ} (h : 0 < escape c z) (n : ℕ) : orbit c n z ≠ 0 := by
  intro h1
  have := escape_of_orbit_eq_zero h1
  linarith

include hc

/-- Above every positive level, `orbit c n z / z ^ 2 ^ n` has a continuous logarithm that tends
to zero at infinity. -/
theorem exists_level_log (n : ℕ) {s : ℝ} (hs : 0 < s) : ∃ l : ℂ → ℂ,
    ContinuousOn l {z | s < escape c z} ∧
      (∀ z, s < escape c z → Complex.exp (l z) = orbit c n z / z ^ 2 ^ n) ∧
      Tendsto l (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hs
  obtain ⟨N, R, hR, hcR, hN1, hN2⟩ := exists_iterate_level (c := c) le_rfl hb1
  set D : Set ℂ := {z | ‖orbit c N z‖ ≤ R} with hD
  have hD0 : (0 : ℂ) ∈ D := hN1 0 h0.le
  have hDpre : IsPreconnected D := isPreconnected_sublevel hR hcR N hD0
  have hDb : ∀ z ∈ D, escape c z ≤ b := hN2
  have hDcomp : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (differentiable_orbit c N).continuous.norm continuous_const) ?_
    rw [Bornology.isBounded_def]
    filter_upwards [eventually_level hc b] with z hz hzD
    exact absurd hz (not_lt.2 (hDb z hzD))
  have hdisj : Disjoint D {z | s ≤ escape c z} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h2 : s ≤ escape c z := hz'
    linarith [hDb z hz]
  obtain ⟨d, hd0, hd⟩ := hdisj.exists_thickenings hDcomp
    (isClosed_le continuous_const (continuous_escape_right c))
  have hdist : ∀ a ∈ D, ∀ z ∈ {z | s < escape c z}, d ≤ ‖z - a‖ := by
    intro a ha z hz
    by_contra hcon
    refine Set.disjoint_left.1 hd (Metric.mem_thickening_iff.2 ⟨a, ha, ?_⟩)
      (Metric.self_subset_thickening hd0 _ (show s ≤ escape c z from le_of_lt hz))
    rw [dist_eq_norm]; exact not_le.1 hcon
  obtain ⟨m, hm1, hm2⟩ := exists_roots c n
  have hmD : ∀ a ∈ m, a ∈ D := by
    intro a ha
    refine hN1 a ((escape_of_orbit_eq_zero (n := n) ?_).trans h0.le)
    rw [hm2]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)
  obtain ⟨l, hl1, hl2, hl3⟩ := hasLog_multiset hDpre hD0 hd0 hdist m hmD
  refine ⟨l, hl1, fun z hz => by rw [hl2 z hz, hm1, hm2], hl3.mono_left ?_⟩
  exact le_inf le_rfl (le_principal_iff.2 (eventually_level hc s))

theorem exists_log (n : ℕ) : ∃ l : ℂ → ℂ, ContinuousOn l (basin c) ∧
      (∀ z ∈ basin c, Complex.exp (l z) = orbit c n z / z ^ 2 ^ n) ∧
      Tendsto l (Bornology.cobounded ℂ) (𝓝 0) := by
  classical
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose l hl1 hl2 hl3 using fun k : ℕ => exists_level_log hc h0 n (hpos k)
  have hagree : ∀ (j k : ℕ) (z : ℂ), 1 / ((j : ℝ) + 1) < escape c z →
      1 / ((k : ℝ) + 1) < escape c z → l j z = l k z := by
    intro j k z hj hk
    set s := max (1 / ((j : ℝ) + 1)) (1 / ((k : ℝ) + 1)) with hs
    have hj' : ∀ x, s < escape c x → 1 / ((j : ℝ) + 1) < escape c x :=
      fun x hx => (le_max_left _ _).trans_lt hx
    have hk' : ∀ x, s < escape c x → 1 / ((k : ℝ) + 1) < escape c x :=
      fun x hx => (le_max_right _ _).trans_lt hx
    refine sub_eq_zero.1 (eq_zero_of_log (e := fun x => l j x - l k x)
      (reaches_level c ((hpos j).le.trans (le_max_left _ _)))
      (((hl1 j).mono hj').sub ((hl1 k).mono hk')) (fun x hx => ?_)
      (by simpa using (hl3 j).sub (hl3 k)) z (max_lt hj hk))
    have hx0 : 0 < escape c x := (hpos j).trans (hj' x hx)
    rw [Complex.exp_sub, hl2 j x (hj' x hx), hl2 k x (hk' x hx)]
    exact div_self (div_ne_zero (orbit_ne_zero h0 hx0 n)
      (pow_ne_zero _ (ne_zero_of_basin h0 hx0)))
  have hex : ∀ z, ∃ k : ℕ, 0 < escape c z → 1 / ((k : ℝ) + 1) < escape c z := by
    intro z
    by_cases h : 0 < escape c z
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose κ hκ using hex
  have hE : ∀ (k : ℕ) (z : ℂ), 1 / ((k : ℝ) + 1) < escape c z → l (κ z) z = l k z :=
    fun k z hz => hagree _ _ z (hκ z ((hpos k).trans hz)) hz
  refine ⟨fun z => l (κ z) z, fun a ha => ?_, fun z hz => hl2 _ z (hκ z hz), ?_⟩
  · have hmem := (isOpen_level c (1 / ((κ a : ℝ) + 1))).mem_nhds (hκ a ha)
    refine (((hl1 (κ a)).continuousAt hmem).congr ?_).continuousWithinAt
    filter_upwards [hmem] with z hz using (hE _ z hz).symm
  · refine (hl3 0).congr' ?_
    filter_upwards [eventually_level hc (1 / (((0 : ℕ) : ℝ) + 1))] with z hz using (hE 0 z hz).symm

omit h0 in
theorem ratio_le_of_far {z : ℂ} (hz : 3 ≤ ‖z‖) (n : ℕ) :
    ‖c / orbit c n z ^ 2‖ ≤ 3 / ‖z‖ ^ 2 := by
  have h := (norm_orbit_lower hc hz n).2
  have h1 : 0 < ‖z‖ := by linarith
  rw [norm_div, norm_pow]
  gcongr

omit h0 in
theorem ratio_le_third {z : ℂ} (hz : 3 ≤ ‖z‖) (n : ℕ) : ‖c / orbit c n z ^ 2‖ ≤ 1 / 3 := by
  refine (ratio_le_of_far hc hz n).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

omit h0 in
theorem exists_ratio_le {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, ∀ n ≥ N, ∀ z, s < escape c z →
    ‖c / orbit c n z ^ 2‖ ≤ 1 / 2 := by
  obtain ⟨N₁, hN₁⟩ := escape_uniform 3 (s / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (weight_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < s / 4 by linarith)))
  refine ⟨max N₁ N₂, fun n hn z hz => ?_⟩
  have h1 := (abs_lt.1 (hN₁ n ((le_max_left _ _).trans hn) c z hc)).1
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  have hw := weight_pos n
  have h4 : 2 < logSize (orbit c n z) := by
    have h5 : s / 2 < weight n * logSize (orbit c n z) := by
      change s / 2 < approx c z n; linarith
    by_contra h
    nlinarith [not_lt.1 h]
  have h5 : Real.exp 2 < size (orbit c n z) := (Real.lt_log_iff_exp_lt (size_pos _)).1 h4
  have h6 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h7 : 3 < ‖orbit c n z‖ := by
    rcases lt_max_iff.1 (h6.trans_lt h5) with h | h
    · norm_num at h
    · exact h
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  nlinarith

end Log

end

section

theorem tendsto_inv_norm_sq : Tendsto (fun z : ℂ => 3 / ‖z‖ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)

section Limit

variable {c : ℂ} (hc : ‖c‖ ≤ 3) (h0 : escape c 0 = 0)
include hc h0

/-- The logarithms of consecutive iterates satisfy the recursion that the squaring map
suggests, on every set that reaches infinity and where the correction is small. -/
theorem log_step {E : ℕ → ℂ → ℂ} (hE1 : ∀ n, ContinuousOn (E n) (basin c))
    (hE2 : ∀ n, ∀ z ∈ basin c, Complex.exp (E n z) = orbit c n z / z ^ 2 ^ n)
    (hE3 : ∀ n, Tendsto (E n) (Bornology.cobounded ℂ) (𝓝 0)) {Ω : Set ℂ}
    (hΩ : ReachesInfinity Ω) (hsub : Ω ⊆ basin c) {n : ℕ}
    (hn : ∀ z ∈ Ω, ‖c / orbit c n z ^ 2‖ ≤ 1 / 2) :
    ∀ z ∈ Ω, E (n + 1) z = 2 * E n z + Complex.log (1 + c / orbit c n z ^ 2) := by
  have hslit : ∀ z ∈ Ω, 1 + c / orbit c n z ^ 2 ∈ Complex.slitPlane := by
    intro z hz
    refine mem_slitPlane_of_near_one ?_
    rw [add_sub_cancel_left]
    exact (hn z hz).trans_lt (by norm_num)
  have key := eq_zero_of_log hΩ
    (e := fun z => E (n + 1) z - (2 * E n z + Complex.log (1 + c / orbit c n z ^ 2)))
    ?_ (fun z hz => ?_) ?_
  · intro z hz
    exact sub_eq_zero.1 (key z hz)
  · refine ((hE1 (n + 1)).mono hsub).sub ((continuousOn_const.mul ((hE1 n).mono hsub)).add ?_)
    refine ContinuousOn.clog (continuousOn_const.add ?_) hslit
    exact continuousOn_const.div ((differentiable_orbit c n).continuous.pow 2).continuousOn
      fun z hz => pow_ne_zero _ (orbit_ne_zero h0 (hsub hz) n)
  · have hz0 := hsub hz
    have h1 := orbit_ne_zero h0 hz0 n
    have h2 := orbit_ne_zero h0 hz0 (n + 1)
    have h3 := ne_zero_of_basin h0 hz0
    have h4 := Complex.slitPlane_ne_zero (hslit z hz)
    have h5 : orbit c (n + 1) z / z ^ 2 ^ (n + 1) =
        (orbit c n z / z ^ 2 ^ n) ^ 2 * (1 + c / orbit c n z ^ 2) := by
      change (orbit c n z ^ 2 + c) / z ^ 2 ^ (n + 1) = _
      rw [pow_succ 2 n, pow_mul]
      field_simp
    have h6 : Complex.exp (2 * E n z) = (orbit c n z / z ^ 2 ^ n) ^ 2 := by
      rw [← hE2 n z hz0, ← Complex.exp_nat_mul]; norm_num
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log h4, hE2 _ z hz0, h6, ← h5]
    exact div_self (div_ne_zero h2 (pow_ne_zero _ h3))
  · have h1 : Tendsto (fun z : ℂ => Complex.log (1 + c / orbit c n z ^ 2))
        (Bornology.cobounded ℂ) (𝓝 0) := by
      have h2 : Tendsto (fun z : ℂ => c / orbit c n z ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ tendsto_inv_norm_sq
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz
        exact ratio_le_of_far hc hz n
      have h3 : Tendsto (fun z : ℂ => 1 + c / orbit c n z ^ 2) (Bornology.cobounded ℂ) (𝓝 1) := by
        simpa using h2.const_add 1
      have h4 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h3
      rwa [Complex.log_one] at h4
    simpa using (hE3 (n + 1)).sub (((hE3 n).const_mul 2).add h1)

theorem exists_limit_log : ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (basin c) ∧
      (∀ z ∈ basin c, ‖z * Complex.exp (A z)‖ = Real.exp (escape c z)) ∧
      ∀ z, 3 ≤ ‖z‖ → ‖A z‖ ≤ 9 / 2 / ‖z‖ ^ 2 := by
  choose E hE1 hE2 hE3 using exists_log hc h0
  set a : ℕ → ℂ → ℂ := fun n z => E n z / 2 ^ n with ha
  -- one step, wherever the recursion holds from `N` on
  have hstep : ∀ (Ω : Set ℂ), ReachesInfinity Ω → Ω ⊆ basin c → ∀ N : ℕ,
      (∀ n ≥ N, ∀ z ∈ Ω, ‖c / orbit c n z ^ 2‖ ≤ 1 / 2) → ∀ z ∈ Ω, ∀ B : ℝ,
      (∀ n ≥ N, ‖c / orbit c n z ^ 2‖ ≤ B) → ∀ m,
      dist (a (N + m) z) (a (N + (m + 1)) z) ≤ 3 / 2 * B / 2 / 2 ^ m := by
    intro Ω hΩ hsub N hN z hz B hB m
    have h1 := log_step hc h0 hE1 hE2 hE3 hΩ hsub (hN (N + m) (by omega)) z hz
    have h2 : a (N + m) z - a (N + (m + 1)) z =
        -(Complex.log (1 + c / orbit c (N + m) z ^ 2) / 2 ^ (N + m + 1)) := by
      change E (N + m) z / 2 ^ (N + m) - E (N + m + 1) z / 2 ^ (N + m + 1) = _
      rw [h1, pow_succ]
      field_simp
      ring
    have h3 := Complex.norm_log_one_add_half_le_self (hN (N + m) (by omega) z hz)
    have h4 := hB (N + m) (by omega)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans h4
    rw [dist_eq_norm, h2, norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    have h5 : (2 : ℝ) * 2 ^ m ≤ 2 ^ (N + m + 1) := by
      rw [pow_succ, pow_add, mul_comm]
      have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      have h6 : (0 : ℝ) < 2 ^ m := by positivity
      nlinarith
    calc _ ≤ 3 / 2 * B / 2 ^ (N + m + 1) := by gcongr; linarith
      _ ≤ 3 / 2 * B / (2 * 2 ^ m) := by gcongr
      _ = _ := by rw [div_div]
  have hlev : ∀ s : ℝ, 0 < s → ReachesInfinity {z | s < escape c z} ∧
      {z | s < escape c z} ⊆ basin c := fun s hs =>
    ⟨reaches_level c hs.le, fun z hz => hs.trans hz⟩
  have hex : ∀ z, ∃ y, z ∈ basin c → Tendsto (fun n => a n z) atTop (𝓝 y) := by
    intro z
    by_cases hz : z ∈ basin c
    · have hz' : 0 < escape c z := hz
      obtain ⟨N, hN⟩ := exists_ratio_le hc (half_pos hz')
      obtain ⟨k1, k2⟩ := hlev _ (half_pos hz')
      have h1 := cauchySeq_of_le_geometric_two
        (hstep _ k1 k2 N hN z (half_lt_self hz') _ fun n hn => hN n hn z (half_lt_self hz'))
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h1
      refine ⟨y, fun _ => (tendsto_add_atTop_iff_nat N).1 (hy.congr fun m => ?_)⟩
      rw [add_comm]
    · exact ⟨0, fun h => absurd h hz⟩
  choose A hA using hex
  have hA' : ∀ z ∈ basin c, ∀ N, Tendsto (fun m => a (N + m) z) atTop (𝓝 (A z)) := by
    intro z hz N
    refine ((tendsto_add_atTop_iff_nat N).2 (hA z hz)).congr fun m => ?_
    rw [add_comm]
  have hEd : ∀ n, DifferentiableOn ℂ (E n) (basin c) := by
    intro n z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_of_exp ((hE1 n).continuousAt ((isOpen_basin c).mem_nhds hz))
      (q := fun z => orbit c n z / z ^ 2 ^ n) ?_ ?_
    · exact (differentiable_orbit c n z).div (differentiableAt_id.pow _)
        (pow_ne_zero _ (ne_zero_of_basin h0 hz))
    · filter_upwards [(isOpen_basin c).mem_nhds hz] with y hy using hE2 n y hy
  refine ⟨A, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hloc : TendstoLocallyUniformlyOn a A atTop (basin c) := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      have hx' : 0 < escape c x := hx
      have hs : 0 < escape c x / 2 := half_pos hx'
      have hmem := (isOpen_level c (escape c x / 2)).mem_nhds
        (show escape c x / 2 < escape c x from half_lt_self hx')
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hmem, ?_⟩
      obtain ⟨N, hN⟩ := exists_ratio_le hc hs
      obtain ⟨k1, k2⟩ := hlev _ hs
      have hlim : Tendsto (fun m : ℕ => 3 / 2 * (1 / 2) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
      filter_upwards [eventually_ge_atTop (N + M)] with n hn z hz
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
      have h1 := dist_le_of_le_geometric_two_of_tendsto
        (hstep _ k1 k2 N hN z hz _ fun n hn => hN n hn z hz) (hA' z (k2 hz) N) m
      rw [dist_comm]
      exact h1.trans_lt (hM m (by omega))
    exact hloc.differentiableOn (Eventually.of_forall fun n => (hEd n).div_const _)
      (isOpen_basin c)
  · have hz' : 0 < escape c z := hz
    have h1 : Tendsto (fun n => ‖z * Complex.exp (a n z)‖) atTop (𝓝 ‖z * Complex.exp (A z)‖) :=
      ((Complex.continuous_exp.tendsto _).comp (hA z hz)).const_mul z |>.norm
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun n => Real.exp (approx c z n)) atTop (𝓝 (Real.exp (escape c z))) :=
      (Real.continuous_exp.tendsto _).comp (escape_tendsto c z)
    refine h2.congr' ?_
    filter_upwards [(escape_tendsto c z).eventually (lt_mem_nhds hz')] with n hn
    have h3 : 0 < logSize (orbit c n z) := by
      by_contra h
      have h4 := mul_nonpos_of_nonneg_of_nonpos (weight_pos n).le (not_lt.1 h)
      exact absurd hn (not_lt.2 h4)
    have h4 : 1 < size (orbit c n z) := (Real.log_pos_iff (size_pos _).le).1 h3
    have h5 : size (orbit c n z) = ‖orbit c n z‖ := by
      rcases lt_max_iff.1 h4 with h | h
      · exact absurd h (lt_irrefl _)
      · exact max_eq_right h.le
    have hz0 := ne_zero_of_basin h0 hz'
    have h6 : ‖z * Complex.exp (a n z)‖ ^ 2 ^ n = ‖orbit c n z‖ := by
      rw [← norm_pow, mul_pow, ← Complex.exp_nat_mul]
      have h7 : ((2 ^ n : ℕ) : ℂ) * a n z = E n z := by
        change ((2 ^ n : ℕ) : ℂ) * (E n z / 2 ^ n) = E n z
        push_cast
        field_simp
      rw [h7, hE2 n z hz]
      congr 1
      field_simp
    have h7 : 0 < ‖z * Complex.exp (a n z)‖ :=
      norm_pos_iff.2 (mul_ne_zero hz0 (Complex.exp_ne_zero _))
    have h8 : approx c z n = Real.log ‖z * Complex.exp (a n z)‖ := by
      have h9 : weight n * (2 : ℝ) ^ n = 1 := by rw [weight, ← mul_pow]; norm_num
      rw [approx, logSize, h5, ← h6, Real.log_pow]
      push_cast
      rw [← mul_assoc, h9, one_mul]
    rw [h8, Real.exp_log h7]
  · have hΩ := reaches_far 3 (by norm_num)
    have hsub : {z : ℂ | 3 ≤ ‖z‖} ⊆ basin c := fun z hz => escape_pos_of_far hc hz
    have hE0 : E 0 z = 0 := by
      refine eq_zero_of_log hΩ ((hE1 0).mono hsub) (fun z hz => ?_) (hE3 0) z hz
      rw [hE2 0 z (hsub hz)]
      simp [orbit, ne_zero_of_basin h0 (hsub hz)]
    have h1 := dist_le_of_le_geometric_two_of_tendsto₀
      (hstep _ hΩ hsub 0 (fun n _ z hz => (ratio_le_third hc hz n).trans (by norm_num)) z hz _
        fun n _ => ratio_le_of_far hc hz n) (hA' z (hsub hz) 0)
    have h2 : a (0 + 0) z = 0 := by simp [ha, hE0]
    rw [h2, dist_zero_left] at h1
    refine h1.trans (le_of_eq ?_)
    ring

end Limit

/-- The exterior map of the filled Julia set of `z ↦ z ^ 2 + c`, with its functional equation
and a normalization at infinity that does not depend on `c`. -/
structure IsExterior (c : ℂ) (Φ : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ Φ (basin c)
  norm_eq : ∀ z ∈ basin c, ‖Φ z‖ = Real.exp (escape c z)
  near : ∀ z, 3 ≤ ‖z‖ → ‖Φ z / z - 1‖ ≤ 9 / ‖z‖ ^ 2
  functional : ∀ z ∈ basin c, Φ (z ^ 2 + c) = Φ z ^ 2
  exists_log : ∃ A : ℂ → ℂ, ContinuousOn A (basin c) ∧
    (∀ z ∈ basin c, Φ z = z * Complex.exp (A z)) ∧ ∀ z, 3 ≤ ‖z‖ → ‖A z‖ ≤ 9 / 2 / ‖z‖ ^ 2

theorem mem_basin_step {c z : ℂ} : z ^ 2 + c ∈ basin c ↔ z ∈ basin c := by
  change 0 < escape c (z ^ 2 + c) ↔ 0 < escape c z
  rw [escape_step]
  constructor <;> intro h <;> linarith

/-- A holomorphic function of modulus one on the basin with limit one at infinity is one. -/
theorem eq_one_of_norm_one {c : ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (basin c))
    (h1 : ∀ z ∈ basin c, ‖g z‖ = 1) (h2 : Tendsto g (Bornology.cobounded ℂ) (𝓝 1)) :
    ∀ z ∈ basin c, g z = 1 := by
  intro z hz
  by_contra hne
  have hloc : ∀ᶠ y in 𝓝 z, g y = g z := by
    have hmem := (isOpen_basin c).mem_nhds hz
    refine Complex.eventually_eq_of_isLocalMax_norm ?_ ?_
    · filter_upwards [hmem] with y hy using hg.differentiableAt ((isOpen_basin c).mem_nhds hy)
    · filter_upwards [hmem] with y hy
      change ‖g y‖ ≤ ‖g z‖
      rw [h1 y hy, h1 z hz]
  have hev := h2.eventually_ne (Ne.symm hne)
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 hev
  obtain ⟨T, hT, hzT, hTΩ, w, hwT, hw⟩ := reaches_level c le_rfl z hz ρ
  have han : AnalyticOnNhd ℂ g T := fun x hx => hg.analyticAt ((isOpen_basin c).mem_nhds (hTΩ hx))
  have heq := han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => g z)
    analyticOnNhd_const hT hzT hloc
  exact hρ _ hw w rfl (heq hwT)

theorem exists_isExterior {c : ℂ} (hc : ‖c‖ ≤ 3) (h0 : escape c 0 = 0) :
    ∃ Φ : ℂ → ℂ, IsExterior c Φ := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_limit_log hc h0
  have hd : DifferentiableOn ℂ (fun z => z * Complex.exp (A z)) (basin c) :=
    differentiableOn_id.mul hA1.cexp
  have hnear : ∀ z : ℂ, 3 ≤ ‖z‖ → ‖z * Complex.exp (A z) / z - 1‖ ≤ 9 / ‖z‖ ^ 2 := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1 := hA3 z hz
    have h2 : 9 / 2 / ‖z‖ ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [mul_div_cancel_left₀ _ hz0]
    refine (Complex.norm_exp_sub_one_le (h1.trans h2)).trans ?_
    calc 2 * ‖A z‖ ≤ 2 * (9 / 2 / ‖z‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hlim : Tendsto (fun z => z * Complex.exp (A z) / z) (Bornology.cobounded ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℂ => 9 / ‖z‖ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz using hnear z hz
  refine ⟨fun z => z * Complex.exp (A z), hd, hA2, hnear, ?_,
    A, hA1.continuousOn, fun _ _ => rfl, hA3⟩
  set Φ := fun z => z * Complex.exp (A z) with hΦ
  have hne : ∀ z ∈ basin c, Φ z ≠ 0 := fun z hz =>
    mul_ne_zero (ne_zero_of_basin h0 hz) (Complex.exp_ne_zero _)
  have hstepd : Differentiable ℂ fun z : ℂ => z ^ 2 + c := by fun_prop
  have hstepc : Tendsto (fun z : ℂ => z ^ 2 + c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ ?_ (tendsto_norm_cobounded_atTop (E := ℂ))
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz
    exact (norm_orbit_lower hc hz 1).2
  have key := eq_one_of_norm_one (c := c) (g := fun z => Φ (z ^ 2 + c) / Φ z ^ 2) ?_ ?_ ?_
  · intro z hz
    exact (div_eq_one_iff_eq (pow_ne_zero _ (hne z hz))).1 (key z hz)
  · exact (hd.comp hstepd.differentiableOn fun z hz => mem_basin_step.2 hz).div (hd.pow 2)
      fun z hz => pow_ne_zero _ (hne z hz)
  · intro z hz
    rw [norm_div, norm_pow, hA2 _ (mem_basin_step.2 hz), hA2 z hz, escape_step, ← Real.exp_nat_mul]
    exact div_self (Real.exp_pos _).ne'
  · have h1 := hlim.comp hstepc
    have h2 : Tendsto (fun z : ℂ => (z ^ 2 + c) / z ^ 2) (Bornology.cobounded ℂ) (𝓝 1) := by
      have h3 : Tendsto (fun z : ℂ => c / z ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ tendsto_inv_norm_sq
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz
        exact ratio_le_of_far hc hz 0
      have h4 : Tendsto (fun z : ℂ => 1 + c / z ^ 2) (Bornology.cobounded ℂ) (𝓝 1) := by
        simpa using h3.const_add 1
      refine h4.congr' ?_
      filter_upwards [eventually_level hc 0] with z hz
      have := ne_zero_of_basin h0 hz
      field_simp
    have h3 := (h1.mul h2).div (hlim.pow 2) (by norm_num)
    rw [one_mul, one_pow, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_level hc 0] with z hz
    have k1 := ne_zero_of_basin h0 hz
    have k2 : z ^ 2 + c ≠ 0 := ne_zero_of_basin h0 (mem_basin_step.2 hz)
    have k3 := hne z hz
    simp only [Function.comp_apply]
    change Φ (z ^ 2 + c) / (z ^ 2 + c) * ((z ^ 2 + c) / z ^ 2) / (Φ z / z) ^ 2 = _
    field_simp

end

section

/-- Orbits of points above a positive level become large at a uniform time. -/
theorem exists_orbit_large {s : ℝ} (hs : 0 < s) (L : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ c z : ℂ,
    ‖c‖ ≤ 3 → s < escape c z → L ≤ ‖orbit c n z‖ := by
  obtain ⟨N₁, hN₁⟩ := escape_uniform 3 (s / 2) (by linarith)
  set M := max L 1 + 1 with hM
  have hM1 : 1 < M := by have := le_max_right L 1; linarith
  have hlog : 0 < Real.log M := Real.log_pos hM1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (weight_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < s / 2 / Real.log M by positivity)))
  refine ⟨max N₁ N₂, fun n hn c z hc hz => ?_⟩
  have h1 := (abs_lt.1 (hN₁ n ((le_max_left _ _).trans hn) c z hc)).1
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  have hw := weight_pos n
  rw [lt_div_iff₀ hlog] at h2
  have h5 : s / 2 < weight n * logSize (orbit c n z) := by
    change s / 2 < approx c z n; linarith
  have h4 : Real.log M < logSize (orbit c n z) := by
    by_contra h
    nlinarith [not_lt.1 h]
  have h6 : M < size (orbit c n z) := (Real.log_lt_log_iff (by linarith) (size_pos _)).1 h4
  rcases lt_max_iff.1 h6 with h | h
  · linarith
  · have := le_max_left L 1; linarith

theorem basin_of_norm {c z : ℂ} (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) : z ∈ basin c :=
  escape_pos_of_far hc hz

variable {c : ℂ} {Φ : ℂ → ℂ} (hc : ‖c‖ ≤ 3) (h0 : escape c 0 = 0) (h : IsExterior c Φ)

include h in
theorem IsExterior.one_lt {z : ℂ} (hz : z ∈ basin c) : 1 < ‖Φ z‖ := by
  rw [h.norm_eq z hz]; exact Real.one_lt_exp_iff.2 hz

include h in
theorem IsExterior.ne_zero {z : ℂ} (hz : z ∈ basin c) : Φ z ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans (h.one_lt hz))

include h in
theorem IsExterior.sub_le {z : ℂ} (hz : 3 ≤ ‖z‖) : ‖Φ z - z‖ ≤ 9 / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have h1 := h.near z hz
  have h2 : Φ z - z = (Φ z / z - 1) * z := by
    have := norm_pos_iff.1 hz0
    field_simp
  rw [h2, norm_mul]
  calc _ ≤ 9 / ‖z‖ ^ 2 * ‖z‖ := by gcongr
    _ = _ := by field_simp

include h in
theorem IsExterior.tendsto_div : Tendsto (fun z => Φ z / z) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ => 9 / ‖z‖ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with z hz using h.near z hz

include hc h

omit hc in
theorem IsExterior.differentiableAt {z : ℂ} (hz : z ∈ basin c) : DifferentiableAt ℂ Φ z :=
  h.differentiableOn.differentiableAt ((isOpen_basin c).mem_nhds hz)

theorem IsExterior.deriv_sub_le {z : ℂ} (hz : 12 ≤ ‖z‖) : ‖deriv (fun x => Φ x - x) z‖ ≤ 1 / 4 := by
  have hfar : ∀ x ∈ Metric.closedBall z 6, 6 ≤ ‖x‖ := by
    intro x hx
    have h1 := norm_sub_norm_le z x
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    linarith
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 6) (C := 3 / 2)
    (f := fun x => Φ x - x) (by norm_num) ?_ ?_
  · linarith
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by norm_num)]
    exact fun x hx => ((h.differentiableAt (basin_of_norm hc
      (by linarith [hfar x hx]))).sub differentiableAt_id).differentiableWithinAt
  · intro x hx
    have h2 := hfar x (Metric.sphere_subset_closedBall hx)
    refine (h.sub_le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith

theorem IsExterior.lipschitz_far {a b : ℂ} (ha : 24 ≤ ‖a‖) (hb : ‖b - a‖ ≤ 12) :
    ‖(Φ b - b) - (Φ a - a)‖ ≤ 1 / 4 * ‖b - a‖ := by
  have hfar : ∀ x ∈ Metric.closedBall a 12, 12 ≤ ‖x‖ := by
    intro x hx
    have h1 := norm_sub_norm_le a x
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    linarith
  refine (convex_closedBall a 12).norm_image_sub_le_of_norm_deriv_le (f := fun x => Φ x - x)
    (fun x hx => (h.differentiableAt (basin_of_norm hc
      (by linarith [hfar x hx]))).sub differentiableAt_id)
    (fun x hx => h.deriv_sub_le hc (hfar x hx)) (Metric.mem_closedBall_self (by norm_num)) ?_
  rw [Metric.mem_closedBall, dist_eq_norm]; exact hb

theorem IsExterior.inj_far {a b : ℂ} (ha : 24 ≤ ‖a‖) (hb : 24 ≤ ‖b‖) (hab : Φ a = Φ b) : a = b := by
  have h1 := h.sub_le (z := a) (by linarith)
  have h2 := h.sub_le (z := b) (by linarith)
  have h3 : 9 / ‖a‖ ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h4 : 9 / ‖b‖ ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have e : (Φ b - b) - (Φ a - a) = -(b - a) := by rw [hab]; ring
  have h5 : ‖b - a‖ ≤ 12 := by
    rw [← norm_neg, ← e]
    have := norm_sub_le (Φ b - b) (Φ a - a)
    linarith
  have h6 := h.lipschitz_far hc ha h5
  rw [e, norm_neg] at h6
  have h7 : ‖b - a‖ = 0 := by linarith [norm_nonneg (b - a)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h7)).symm

theorem IsExterior.deriv_far {z : ℂ} (hz : 12 ≤ ‖z‖) : deriv Φ z ≠ 0 := by
  intro h1
  have h2 := h.deriv_sub_le hc hz
  have h3 := h.differentiableAt (basin_of_norm hc (by linarith : 3 ≤ ‖z‖))
  have h4 : deriv (fun x => Φ x - x) z = deriv Φ z - 1 :=
    (h3.hasDerivAt.sub (hasDerivAt_id z)).deriv
  rw [h4, h1] at h2
  norm_num at h2

theorem IsExterior.surj_far {w : ℂ} (hw : 48 ≤ ‖w‖) : ∃ z, 3 ≤ ‖z‖ ∧ Φ z = w := by
  have hfar : ∀ x ∈ Metric.closedBall w 12, 36 ≤ ‖x‖ := by
    intro x hx
    have h1 := norm_sub_norm_le w x
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    linarith
  have hsmall : ∀ x ∈ Metric.closedBall w 12, ‖Φ x - x‖ ≤ 1 / 4 := by
    intro x hx
    have h2 := hfar x hx
    refine (h.sub_le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hww := hsmall w (Metric.mem_closedBall_self (by norm_num))
  have hd : DiffContOnCl ℂ Φ (Metric.ball w 12) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w (by norm_num)]
    exact fun x hx => (h.differentiableAt (basin_of_norm hc
      (by linarith [hfar x hx]))).differentiableWithinAt
  have hs : ∀ z ∈ Metric.sphere w 12, (11 : ℝ) ≤ ‖Φ z - Φ w‖ := by
    intro z hz
    have h1 := hsmall z (Metric.sphere_subset_closedBall hz)
    have h2 : ‖z - w‖ = 12 := by rw [← dist_eq_norm]; exact hz
    have h3 : z - w = (Φ z - Φ w) - ((Φ z - z) - (Φ w - w)) := by ring
    have h4 := norm_sub_le (Φ z - Φ w) ((Φ z - z) - (Φ w - w))
    rw [← h3, h2] at h4
    have h5 := norm_sub_le (Φ z - z) (Φ w - w)
    linarith
  have hfreq : ∃ᶠ z in 𝓝 w, Φ z ≠ Φ w := by
    intro hev
    refine h.deriv_far hc (by linarith : 12 ≤ ‖w‖) ?_
    have : Φ =ᶠ[𝓝 w] fun _ => Φ w := by
      filter_upwards [hev] with z hz using not_not.1 hz
    rw [this.deriv_eq, deriv_const]
  have h1 := hd.ball_subset_image_closedBall (by norm_num) hs hfreq
  obtain ⟨z, hz, hz'⟩ := h1 (show w ∈ Metric.ball (Φ w) (11 / 2) by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]; linarith)
  exact ⟨z, by linarith [hfar z hz], hz'⟩

include h0

theorem IsExterior.map_neg {z : ℂ} (hz : z ∈ basin c) : Φ (-z) = -Φ z := by
  have hneg : ∀ z ∈ basin c, -z ∈ basin c := fun z hz => by
    rw [← mem_basin_step, neg_sq, mem_basin_step]; exact hz
  have key := eq_one_of_norm_one (c := c) (g := fun z => Φ (-z) / -Φ z) ?_ ?_ ?_ z hz
  · exact (div_eq_one_iff_eq (neg_ne_zero.2 (h.ne_zero hz))).1 key
  · exact (h.differentiableOn.comp differentiable_neg.differentiableOn hneg).div
      h.differentiableOn.neg fun z hz => neg_ne_zero.2 (h.ne_zero hz)
  · intro z hz
    have h1 : escape c (-z) = escape c z := by
      have h2 := escape_step c (-z)
      rw [neg_sq, escape_step] at h2
      linarith
    rw [norm_div, norm_neg, h.norm_eq _ (hneg z hz), h.norm_eq z hz, h1]
    exact div_self (Real.exp_pos _).ne'
  · have h1 : Tendsto (fun z : ℂ => -z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_norm_cobounded_atTop (E := ℂ)
    have h2 := (h.tendsto_div.comp h1).div h.tendsto_div one_ne_zero
    rw [div_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_level hc 0] with z hz
    have k1 := ne_zero_of_basin h0 hz
    have k2 := h.ne_zero hz
    change Φ (-z) / -z / (Φ z / z) = Φ (-z) / -Φ z
    field_simp

omit hc h h0 in
theorem exists_far_time (hc : ‖c‖ ≤ 3) {z : ℂ} (hz : z ∈ basin c) (L : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, L ≤ ‖orbit c n z‖ := by
  have hz' : 0 < escape c z := hz
  obtain ⟨N, hN⟩ := exists_orbit_large (half_pos hz') L
  exact ⟨N, fun n hn => hN n hn c z hc (half_lt_self hz')⟩

theorem IsExterior.injOn : InjOn Φ (basin c) := by
  have key : ∀ n : ℕ, ∀ a ∈ basin c, ∀ b ∈ basin c, 24 ≤ ‖orbit c n a‖ → 24 ≤ ‖orbit c n b‖ →
      Φ a = Φ b → a = b := by
    intro n
    induction n with
    | zero => exact fun a _ b _ h1 h2 h3 => h.inj_far hc h1 h2 h3
    | succ n ih =>
      intro a ha b hb h1 h2 h3
      rw [← orbit_shift] at h1 h2
      have h4 := ih _ (mem_basin_step.2 ha) _ (mem_basin_step.2 hb) h1 h2
        (by rw [h.functional a ha, h.functional b hb, h3])
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h4) with h5 | h5
      · exact h5
      · rw [h5, h.map_neg hc h0 hb] at h3
        exact absurd (self_eq_neg.1 h3.symm) (h.ne_zero hb)
  intro a ha b hb hab
  obtain ⟨N, hN⟩ := exists_far_time hc ha 24
  obtain ⟨M, hM⟩ := exists_far_time hc hb 24
  exact key (max N M) a ha b hb (hN _ (le_max_left _ _)) (hM _ (le_max_right _ _)) hab

theorem IsExterior.deriv_ne_zero {z : ℂ} (hz : z ∈ basin c) : deriv Φ z ≠ 0 := by
  have key : ∀ n : ℕ, ∀ a ∈ basin c, 12 ≤ ‖orbit c n a‖ → deriv Φ a ≠ 0 := by
    intro n
    induction n with
    | zero => exact fun a _ h1 => h.deriv_far hc h1
    | succ n ih =>
      intro a ha h1 h2
      rw [← orbit_shift] at h1
      have h3 := ih _ (mem_basin_step.2 ha) h1
      have h4 : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * a) a := by
        simpa using (hasDerivAt_pow 2 a).add_const c
      have h5 := (h.differentiableAt (mem_basin_step.2 ha)).hasDerivAt.comp a h4
      have h6 := (h.differentiableAt ha).hasDerivAt.pow 2
      have h7 : (Φ ∘ fun x : ℂ => x ^ 2 + c) =ᶠ[𝓝 a] Φ ^ 2 := by
        filter_upwards [(isOpen_basin c).mem_nhds ha] with x hx using h.functional x hx
      have h8 := h7.deriv_eq
      rw [h5.deriv, h6.deriv, h2, mul_zero] at h8
      exact mul_ne_zero h3 (mul_ne_zero two_ne_zero (ne_zero_of_basin h0 ha)) h8
  obtain ⟨N, hN⟩ := exists_far_time hc hz 12
  exact key N z hz (hN N le_rfl)

theorem IsExterior.surjOn : SurjOn Φ (basin c) {w : ℂ | 1 < ‖w‖} := by
  have key : ∀ n : ℕ, ∀ w : ℂ, 48 ≤ ‖w‖ ^ 2 ^ n → ∃ z ∈ basin c, Φ z = w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      obtain ⟨z, h1, h2⟩ := h.surj_far hc (by simpa using hw)
      exact ⟨z, basin_of_norm hc h1, h2⟩
    | succ n ih =>
      intro w hw
      obtain ⟨ζ, h1, h2⟩ := ih (w ^ 2) (by rw [norm_pow, ← pow_mul, ← pow_succ']; exact hw)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ - c) (n := 2) (by norm_num)
      have h3 : z ^ 2 + c = ζ := by rw [hz]; ring
      have h4 : z ∈ basin c := by rw [← mem_basin_step, h3]; exact h1
      have h5 := h.functional z h4
      rw [h3, h2] at h5
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
      · exact ⟨z, h4, h6.symm⟩
      · refine ⟨-z, ?_, ?_⟩
        · rw [← mem_basin_step, neg_sq, mem_basin_step]; exact h4
        · rw [h.map_neg hc h0 h4, h6]
  intro w hw
  have hw' : 1 < ‖w‖ := hw
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hw').comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually_ge_atTop 48 |>.exists
  exact key n w hn

theorem IsExterior.bijOn : BijOn Φ (basin c) {w : ℂ | 1 < ‖w‖} :=
  ⟨fun _ hz => h.one_lt hz, h.injOn hc h0, h.surjOn hc h0⟩

end

section

/-- The parameters that do not escape. -/
def bounded : Set ℂ := {c | parameterEscape c = 0}

theorem bounded_norm {c : ℂ} (h : c ∈ bounded) : ‖c‖ ≤ 3 := norm_le_three_of_zero c h

theorem bounded_escape {c : ℂ} (h : c ∈ bounded) : escape c 0 = 0 := escape_critical_zero h

open Classical in
/-- The exterior map of the filled Julia set, for a parameter that does not escape. -/
noncomputable def phi (c : ℂ) : ℂ → ℂ :=
  if h : ∃ Φ : ℂ → ℂ, IsExterior c Φ then Classical.choose h else id

theorem isExterior_phi {c : ℂ} (h : c ∈ bounded) : IsExterior c (phi c) := by
  have h1 := exists_isExterior (bounded_norm h) (bounded_escape h)
  rw [phi, dif_pos h1]
  exact Classical.choose_spec h1

/-- The inverse of the exterior map. -/
noncomputable def psi (c : ℂ) : ℂ → ℂ := Function.invFunOn (phi c) (basin c)

theorem mem_basin_iterate {c z : ℂ} (hz : z ∈ basin c) (n : ℕ) : orbit c n z ∈ basin c := by
  have h : 0 < escape c z := hz
  change 0 < escape c (orbit c n z)
  rw [escape_iterate]; positivity

theorem phi_iterate {c z : ℂ} (h : c ∈ bounded) (hz : z ∈ basin c) (n : ℕ) :
    phi c (orbit c n z) = phi c z ^ 2 ^ n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit, (isExterior_phi h).functional _ (mem_basin_iterate hz n), ih, ← pow_mul, ← pow_succ]

theorem near_one_mul {a b d : ℂ} (ha : ‖a - 1‖ ≤ 1 / 50) (hb : ‖b - 1‖ ≤ 1 / 50)
    (hd : ‖d - 1‖ ≤ 1 / 50) : ‖a * b / d - 1‖ ≤ 1 / 4 := by
  have h1 : 49 / 50 ≤ ‖d‖ := by
    have := norm_sub_norm_le (1 : ℂ) d
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hd0 : d ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 : ‖b‖ ≤ 51 / 50 := by
    have := norm_sub_norm_le b 1
    rw [norm_one] at this
    linarith
  have e : a * b / d - 1 = ((a - 1) * b + (b - 1) - (d - 1)) / d := by field_simp; ring
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  have h3 := norm_sub_le ((a - 1) * b + (b - 1)) (d - 1)
  have h4 := norm_add_le ((a - 1) * b) (b - 1)
  rw [norm_mul] at h4
  have h5 : ‖a - 1‖ * ‖b‖ ≤ 1 / 50 * (51 / 50) := by gcongr
  linarith

/-- The logarithms of the exterior maps for nearby parameters are close, on a neighborhood of a
point of the basin. -/
theorem exists_close {c₀ z₀ : ℂ} (hc₀ : c₀ ∈ bounded) (hz₀ : z₀ ∈ basin c₀) (n : ℕ) :
    ∃ r > 0, Metric.closedBall z₀ r ⊆ basin c₀ ∧ ∃ m ≥ n, ∀ᶠ c in 𝓝 c₀, c ∈ bounded →
      ∀ z ∈ Metric.closedBall z₀ r, ∃ e : ℂ, ‖e‖ ≤ 1 / 2 ^ m ∧
        phi c z = phi c₀ z * Complex.exp e := by
  have hz₀' : 0 < escape c₀ z₀ := hz₀
  set s := escape c₀ z₀ / 2 with hs
  have hs0 : 0 < s := half_pos hz₀'
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_level c₀ s).mem_nhds (show s < escape c₀ z₀ from half_lt_self hz₀'))
  obtain ⟨M, hM⟩ := exists_orbit_large hs0 50
  set m := max n M with hm
  have hlarge := hM m (le_max_right _ _)
  set ρ : ℝ := 9 * 2 ^ m + 3 with hρ
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨T, hT1, hT2, hzT, hT3, w, hwT, hw⟩ := exists_escape_path (c := c₀) (z := z₀) hs0.le
    (half_lt_self hz₀') ρ
  set K := Metric.closedBall z₀ r ∪ T with hK
  have hKc : IsCompact K := (isCompact_closedBall z₀ r).union hT1
  have hKp : IsPreconnected K := (convex_closedBall z₀ r).isPreconnected.union z₀
    (Metric.mem_closedBall_self hr0.le) hzT hT2
  have hKs : ∀ z ∈ K, s < escape c₀ z := fun z hz => hz.elim (fun h => hr h) (hT3 z)
  have hKb : ∀ z ∈ K, z ∈ basin c₀ := fun z hz => hs0.trans (hKs z hz)
  have hne : ∀ z ∈ K, orbit c₀ m z ≠ 0 := fun z hz =>
    orbit_ne_zero (bounded_escape hc₀) (hKb z hz) m
  have e1 : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ K, s < escape c z := by
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    exact (isOpen_lt continuous_const escape_continuous).mem_nhds (hKs z hz)
  have e2 : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ K, ‖orbit c m z / orbit c₀ m z - 1‖ ≤ 1 / 50 := by
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    have h1 : ContinuousAt (fun x : ℂ × ℂ => orbit x.1 m x.2 / orbit c₀ m x.2) (c₀, z) := by
      refine (orbit_continuous m).continuousAt.div ?_ (hne z hz)
      exact ((orbit_continuous m).comp (continuous_const.prodMk continuous_snd)).continuousAt
    have h2 := h1.tendsto
    simp only [div_self (hne z hz)] at h2
    filter_upwards [h2 (Metric.closedBall_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 50))] with x hx
    simpa [dist_eq_norm] using hx
  refine ⟨r, hr0, fun z hz => hs0.trans (hr hz), m, le_max_left _ _, ?_⟩
  filter_upwards [e1, e2] with c h1 h2 hc
  have H := isExterior_phi hc
  have H₀ := isExterior_phi hc₀
  have hKb' : ∀ z ∈ K, z ∈ basin c := fun z hz => hs0.trans (h1 z hz)
  obtain ⟨A, hA1, hA2, hA3⟩ := H.exists_log
  obtain ⟨B, hB1, hB2, hB3⟩ := H₀.exists_log
  -- the quotient at the time `m`
  set g : ℂ → ℂ := fun z => phi c (orbit c m z) / phi c₀ (orbit c₀ m z) with hg
  have hgnear : ∀ z ∈ K, ‖g z - 1‖ ≤ 1 / 4 := by
    intro z hz
    have k1 := hlarge c z (bounded_norm hc) (h1 z hz)
    have k2 := hlarge c₀ z (bounded_norm hc₀) (hKs z hz)
    have k3 : ∀ x : ℂ, 50 ≤ ‖x‖ → 9 / ‖x‖ ^ 2 ≤ 1 / 50 := by
      intro x hx
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have k4 := near_one_mul ((H.near _ (by linarith)).trans (k3 _ k1)) (h2 z hz)
      ((H₀.near _ (by linarith)).trans (k3 _ k2))
    have k5 : orbit c m z ≠ 0 := norm_pos_iff.1 (by linarith)
    have k6 := hne z hz
    have k7 := H₀.ne_zero (mem_basin_iterate (hKb z hz) m)
    have e : phi c (orbit c m z) / orbit c m z * (orbit c m z / orbit c₀ m z) /
        (phi c₀ (orbit c₀ m z) / orbit c₀ m z) = g z := by
      simp only [hg]
      field_simp
    rwa [e] at k4
  have hgc : ContinuousOn g K := by
    refine (H.differentiableOn.continuousOn.comp (differentiable_orbit c m).continuous.continuousOn
      fun z hz => mem_basin_iterate (hKb' z hz) m).div
      (H₀.differentiableOn.continuousOn.comp (differentiable_orbit c₀ m).continuous.continuousOn
      fun z hz => mem_basin_iterate (hKb z hz) m) fun z hz => ?_
    exact H₀.ne_zero (mem_basin_iterate (hKb z hz) m)
  set e : ℂ → ℂ := fun z => (2 ^ m : ℕ) * (A z - B z) - Complex.log (g z) with he
  have hec : ContinuousOn e K :=
    (continuousOn_const.mul ((hA1.mono hKb').sub (hB1.mono hKb))).sub
      (hgc.clog fun z hz => MandelbrotRays.mem_slitPlane_near (hgnear z hz))
  have hee : ∀ z ∈ K, Complex.exp (e z) = 1 := by
    intro z hz
    have k0 : g z ≠ 0 := Complex.slitPlane_ne_zero (MandelbrotRays.mem_slitPlane_near (hgnear z hz))
    have k1 := phi_iterate hc (hKb' z hz) m
    have k2 := phi_iterate hc₀ (hKb z hz) m
    have k3 := ne_zero_of_basin (bounded_escape hc₀) (hKb z hz)
    have k4 : Complex.exp ((2 ^ m : ℕ) * (A z - B z)) = g z := by
      simp only [hg]
      rw [k1, k2, hA2 z (hKb' z hz), hB2 z (hKb z hz), Complex.exp_nat_mul, Complex.exp_sub]
      have k5 := Complex.exp_ne_zero (B z)
      rw [← div_pow]
      congr 1
      field_simp
    simp only [he]
    rw [Complex.exp_sub, k4, Complex.exp_log k0, div_self k0]
  have hwK : w ∈ K := Or.inr hwT
  have hew : e w = 0 := by
    refine eq_zero_of_exp_eq_one (hee w hwK) ?_
    have hρ3 : 3 ≤ ρ := by rw [hρ]; nlinarith
    have k1 := hA3 w (by linarith)
    have k2 := hB3 w (by linarith)
    have k3 := MandelbrotRays.norm_log_le (hgnear w hwK)
    have k0 : 0 < ‖w‖ := by linarith
    have k4 : 9 / 2 / ‖w‖ ^ 2 ≤ 1 / (2 * 2 ^ m) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 9 * (2 : ℝ) ^ m ≤ ‖w‖ := by linarith
      nlinarith
    have k5 : ‖((2 ^ m : ℕ) : ℂ) * (A w - B w)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_natCast]
      push_cast
      have k6 := norm_sub_le (A w) (B w)
      calc (2 : ℝ) ^ m * ‖A w - B w‖ ≤ 2 ^ m * (1 / (2 * 2 ^ m) + 1 / (2 * 2 ^ m)) := by
            gcongr; linarith
        _ = 1 := by field_simp; norm_num
    have k7 := norm_sub_le (((2 ^ m : ℕ) : ℂ) * (A w - B w)) (Complex.log (g w))
    have := Real.two_le_pi
    simp only [he]
    linarith
  intro z hz
  have hzK : z ∈ K := Or.inl hz
  have h3 : e z = 0 := by rw [eq_of_exp_eq_one hKp hec hee hzK hwK, hew]
  refine ⟨A z - B z, ?_, ?_⟩
  · have k1 := MandelbrotRays.norm_log_le (hgnear z hzK)
    rw [← sub_eq_zero.1 h3, norm_mul, Complex.norm_natCast] at k1
    push_cast at k1
    rw [le_div_iff₀ h2m]
    linarith
  · rw [hA2 z (hKb' z hzK), hB2 z (hKb z hzK), mul_assoc, ← Complex.exp_add]
    congr 2; ring

end

section

/-- The exterior maps are jointly continuous in the parameter and the point. -/
theorem phi_tendsto {c₀ z₀ : ℂ} (hc₀ : c₀ ∈ bounded) (hz₀ : z₀ ∈ basin c₀) :
    Tendsto (fun p : ℂ × ℂ => phi p.1 p.2) (𝓝 (c₀, z₀) ⊓ 𝓟 {p | p.1 ∈ bounded})
      (𝓝 (phi c₀ z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have H₀ := isExterior_phi hc₀
  have hcont : ContinuousAt (phi c₀) z₀ :=
    (H₀.differentiableAt hz₀).continuousAt
  set B := ‖phi c₀ z₀‖ + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * B * (1 / 2 : ℝ) ^ n < ε / 2 := by
    have h1 : Tendsto (fun n : ℕ => 2 * B * (1 / 2 : ℝ) ^ n) atTop (𝓝 (2 * B * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨r, hr0, -, m, hm, hev⟩ := exists_close hc₀ hz₀ n
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.closedBall z₀ r ∧ ‖phi c₀ z - phi c₀ z₀‖ < min 1 (ε / 2) := by
    refine Filter.Eventually.and (Metric.closedBall_mem_nhds z₀ hr0) ?_
    have := hcont.eventually (Metric.ball_mem_nhds _ (lt_min one_pos (half_pos hε)))
    simpa [dist_eq_norm] using this
  rw [eventually_inf_principal, nhds_prod_eq]
  filter_upwards [hev.prod_mk h1] with p hp hpM
  obtain ⟨k1, k2, k3⟩ := hp
  obtain ⟨e, he1, he2⟩ := k1 hpM p.2 k2
  have he3 : ‖e‖ ≤ (1 / 2 : ℝ) ^ n := by
    refine he1.trans ?_
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have he4 : ‖e‖ ≤ 1 := he3.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have k4 : ‖phi c₀ p.2‖ ≤ B := by
    have := norm_sub_norm_le (phi c₀ p.2) (phi c₀ z₀)
    have := k3.trans_le (min_le_left _ _)
    linarith
  have k5 := Complex.norm_exp_sub_one_le he4
  have e1 : phi p.1 p.2 - phi c₀ z₀ =
      phi c₀ p.2 * (Complex.exp e - 1) + (phi c₀ p.2 - phi c₀ z₀) := by rw [he2]; ring
  rw [dist_eq_norm, e1]
  have k6 := norm_add_le (phi c₀ p.2 * (Complex.exp e - 1)) (phi c₀ p.2 - phi c₀ z₀)
  rw [norm_mul] at k6
  have k7 : ‖phi c₀ p.2‖ * ‖Complex.exp e - 1‖ ≤ B * (2 * (1 / 2 : ℝ) ^ n) := by gcongr; linarith
  have k8 := k3.trans_le (min_le_right _ _)
  linarith

section Inverse

variable {c : ℂ} (hc : c ∈ bounded)
include hc

theorem phi_bijOn : BijOn (phi c) (basin c) {w : ℂ | 1 < ‖w‖} :=
  (isExterior_phi hc).bijOn (bounded_norm hc) (bounded_escape hc)

theorem psi_mem {w : ℂ} (hw : 1 < ‖w‖) : psi c w ∈ basin c :=
  Function.invFunOn_mem ((phi_bijOn hc).surjOn hw)

theorem phi_psi {w : ℂ} (hw : 1 < ‖w‖) : phi c (psi c w) = w :=
  Function.invFunOn_eq ((phi_bijOn hc).surjOn hw)

theorem psi_phi {z : ℂ} (hz : z ∈ basin c) : psi c (phi c z) = z :=
  (phi_bijOn hc).injOn (psi_mem hc ((phi_bijOn hc).mapsTo hz)) hz
    (phi_psi hc ((phi_bijOn hc).mapsTo hz))

theorem escape_psi {w : ℂ} (hw : 1 < ‖w‖) : escape c (psi c w) = Real.log ‖w‖ := by
  have h := (isExterior_phi hc).norm_eq _ (psi_mem hc hw)
  rw [phi_psi hc hw] at h
  rw [h, Real.log_exp]

theorem psi_injOn : InjOn (psi c) {w : ℂ | 1 < ‖w‖} := fun a ha b hb h => by
  rw [← phi_psi hc ha, ← phi_psi hc hb, h]

omit hc in
theorem one_lt_sq {w : ℂ} (hw : 1 < ‖w‖) : 1 < ‖w ^ 2‖ := by
  rw [norm_pow]; exact one_lt_pow₀ hw two_ne_zero

omit hc in
theorem one_lt_iterate {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) : 1 < ‖w ^ 2 ^ n‖ := by
  rw [norm_pow]; exact one_lt_pow₀ hw (by positivity)

/-- The inverse conjugates the squaring map to `z ↦ z ^ 2 + c`. -/
theorem psi_sq {w : ℂ} (hw : 1 < ‖w‖) : psi c (w ^ 2) = psi c w ^ 2 + c := by
  have h1 := psi_mem hc hw
  have h2 := (isExterior_phi hc).functional _ h1
  rw [phi_psi hc hw] at h2
  rw [← h2, psi_phi hc (mem_basin_step.2 h1)]

theorem psi_iterate {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) : psi c (w ^ 2 ^ n) = orbit c n (psi c w) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [pow_succ, pow_mul, psi_sq hc (one_lt_iterate hw n), ih]
    rfl

theorem psi_strictDeriv {w : ℂ} (hw : 1 < ‖w‖) : ∃ D : ℂ, D ≠ 0 ∧ HasStrictDerivAt (psi c) D w := by
  have H := isExterior_phi hc
  have k1 := psi_mem hc hw
  have han : AnalyticAt ℂ (phi c) (psi c w) :=
    H.differentiableOn.analyticAt ((isOpen_basin c).mem_nhds k1)
  have hne := H.deriv_ne_zero (bounded_norm hc) (bounded_escape hc) k1
  have h := han.hasStrictDerivAt.to_local_left_inverse (g := psi c) hne
    (by filter_upwards [(isOpen_basin c).mem_nhds k1] with z hz using psi_phi hc hz)
  rw [phi_psi hc hw] at h
  exact ⟨_, inv_ne_zero hne, h⟩

omit hc in
theorem isOpen_outside : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm

theorem psi_differentiableOn : DifferentiableOn ℂ (psi c) {w : ℂ | 1 < ‖w‖} := fun w hw => by
  obtain ⟨D, -, h⟩ := psi_strictDeriv hc hw
  exact h.hasDerivAt.differentiableAt.differentiableWithinAt

theorem psi_not_mem {w z : ℂ} (hw : 1 < ‖w‖) (hz : escape c z = 0) : psi c w ≠ z := fun h => by
  have h1 : 0 < escape c (psi c w) := psi_mem hc hw
  rw [h, hz] at h1
  exact lt_irrefl _ h1

end Inverse

/-- The inverses of the exterior maps are jointly continuous in the parameter and the point. -/
theorem psi_tendsto {c₀ w₀ : ℂ} (hc₀ : c₀ ∈ bounded) (hw₀ : 1 < ‖w₀‖) :
    Tendsto (fun p : ℂ × ℂ => psi p.1 p.2) (𝓝 (c₀, w₀) ⊓ 𝓟 {p | p.1 ∈ bounded})
      (𝓝 (psi c₀ w₀)) := by
  set l := 𝓝 (c₀, w₀) ⊓ 𝓟 {p : ℂ × ℂ | p.1 ∈ bounded} with hl
  have hfst : Tendsto (fun p : ℂ × ℂ => p.1) l (𝓝 c₀) :=
    (continuous_fst.tendsto (c₀, w₀)).mono_left inf_le_left
  have hsnd : Tendsto (fun p : ℂ × ℂ => p.2) l (𝓝 w₀) :=
    (continuous_snd.tendsto (c₀, w₀)).mono_left inf_le_left
  have hbd : ∀ᶠ p : ℂ × ℂ in l, p.1 ∈ bounded := eventually_inf_principal.2 (by simp)
  have hout : ∀ᶠ p : ℂ × ℂ in l, 1 < ‖p.2‖ := hsnd.eventually (isOpen_outside.mem_nhds hw₀)
  have hbig : ∀ᶠ p : ℂ × ℂ in l, ‖p.2‖ < ‖w₀‖ + 1 :=
    hsnd.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖w₀‖ < ‖w₀‖ + 1 by linarith))
  set R := max 3 (3 / 2 * (‖w₀‖ + 1)) with hR
  refine IsCompact.tendsto_nhds_of_unique_mapClusterPt (isCompact_closedBall (0 : ℂ) R) ?_ ?_
  · filter_upwards [hbd, hout, hbig] with p h1 h2 h3
    rw [mem_closedBall_zero_iff]
    by_contra h
    have h4 := not_le.1 h
    have h5 : 3 ≤ ‖psi p.1 p.2‖ := (le_max_left _ _).trans h4.le
    have h6 := log_le_escape (bounded_norm h1) h5
    rw [escape_psi h1 h2] at h6
    have h7 := (Real.log_le_log_iff (by positivity) (by linarith)).1 h6
    have h8 := (le_max_right 3 (3 / 2 * (‖w₀‖ + 1))).trans_lt h4
    linarith
  · intro y _ hy
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    have hpair : Tendsto (fun p : ℂ × ℂ => (p.1, psi p.1 p.2)) U (𝓝 (c₀, y)) :=
      (hfst.mono_left hU).prodMk_nhds hUy
    have h1 : escape c₀ y = Real.log ‖w₀‖ := by
      have k1 := (escape_continuous.tendsto (c₀, y)).comp hpair
      have k2 : Tendsto (fun p : ℂ × ℂ => Real.log ‖p.2‖) U (𝓝 (Real.log ‖w₀‖)) :=
        ((Real.continuousAt_log (by linarith)).tendsto.comp hsnd.norm).mono_left hU
      refine tendsto_nhds_unique k1 (k2.congr' ?_)
      filter_upwards [hU hbd, hU hout] with p h1 h2 using (escape_psi h1 h2).symm
    have hyb : y ∈ basin c₀ := by
      change 0 < escape c₀ y
      rw [h1]; exact Real.log_pos hw₀
    have h2 : phi c₀ y = w₀ := by
      have k1 := (phi_tendsto hc₀ hyb).comp (tendsto_inf.2 ⟨hpair, tendsto_principal.2 (hU hbd)⟩)
      refine tendsto_nhds_unique k1 ((hsnd.mono_left hU).congr' ?_)
      filter_upwards [hU hbd, hU hout] with p h1 h2 using (phi_psi h1 h2).symm
    rw [← h2, psi_phi hc₀ hyb]

end

end JuliaExterior
