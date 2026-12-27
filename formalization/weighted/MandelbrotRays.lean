import MandelbrotExterior
import MandelbrotTip

/-!
# Two rays with a common landing point cut the Mandelbrot set

A ray is the image of a straight ray under the inverse `Ψ` of the exterior map.  If two rays land
at one point, they separate the plane, and they cut the archive's Mandelbrot set at that point.

1. If two points lie in one component of the complement of a closed set `Γ`, then
   `(z - b) / (z - a)` has a continuous logarithm on `Γ` that vanishes at infinity
   (`hasLog_of_component`).
2. For two close points on the two sides of a ray, and `Γ` the pair of rays with its landing
   point, there is no such logarithm: its imaginary part changes by a full turn where `Γ` passes
   between them, and hardly at all elsewhere (`IsInverseMap.not_hasLog`).
3. So the two sectors between the rays lie in different open pieces of the complement
   (`IsInverseMap.rays_separate`), and the pieces cut the Mandelbrot set
   (`cutFrom_of_rayPair`).

That rays land, and that their landing points separate a given parameter from every other one,
are hypotheses of the last theorem.
-/

open Set Filter Topology QuadraticEscape

namespace MandelbrotRays

open MandelbrotConnected MandelbrotExterior

section

/-! ### Separation by a closed connected set -/

theorem HasLog.inv' {Ω : Set ℂ} {F : ℂ → ℂ} (h : HasLog Ω F) : HasLog Ω fun z => (F z)⁻¹ := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨fun z => -l z, h1.neg, fun z hz => by rw [Complex.exp_neg, h2 z hz], by simpa using h3.neg⟩

/-- Two points of one component of the complement of a closed set `Γ` are not separated by the
winding of `Γ`: the quotient `(z - b) / (z - a)` has a logarithm on `Γ` that vanishes at
infinity. -/
theorem hasLog_of_component {Γ C : Set ℂ} (hΓ : IsClosed Γ) (hC : IsPreconnected C)
    (hd : Disjoint C Γ) {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) :
    HasLog Γ fun z => (z - b) / (z - a) := by
  have hdist : ∀ x ∈ C, ∃ d > 0, ∀ z ∈ Γ, d ≤ ‖z - x‖ := by
    intro x hx
    have hx' : x ∈ Γᶜ := fun h => Set.disjoint_left.1 hd hx h
    obtain ⟨d, hd0, hd'⟩ := Metric.mem_nhds_iff.1 (hΓ.isOpen_compl.mem_nhds hx')
    refine ⟨d, hd0, fun z hz => ?_⟩
    by_contra h
    exact hd' (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h) hz
  have hne : ∀ x ∈ C, ∀ z ∈ Γ, z - x ≠ 0 := by
    intro x hx z hz h
    obtain ⟨d, hd0, hd'⟩ := hdist x hx
    have := hd' z hz
    rw [h, norm_zero] at this
    linarith
  refine hC.induction₂ (fun a b => HasLog Γ fun z => (z - b) / (z - a)) (fun a ha => ?_)
    (fun a b e ha hb he h1 h2 => ?_) (fun a b ha hb h1 => ?_) ha hb
  · obtain ⟨d, hd0, hd'⟩ := hdist a ha
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds a hd0] with b hb
    exact hasLog_ratio hd' (by rwa [← dist_eq_norm])
  · refine HasLog.mul h1 h2 fun z hz => ?_
    have k1 := hne a ha z hz
    have k2 := hne b hb z hz
    field_simp
  · obtain ⟨l, k1, k2, k3⟩ := HasLog.inv' h1
    exact ⟨l, k1, fun z hz => (k2 z hz).trans (inv_div _ _), k3⟩

/-! ### The inverse of the exterior map -/

/-- `Ψ` is a holomorphic inverse of an exterior map: the escape rate of `Ψ w` is `log ‖w‖`. -/
structure IsInverseMap (Ψ : ℂ → ℂ) : Prop where
  strictDeriv : ∀ w : ℂ, 1 < ‖w‖ → ∃ D : ℂ, D ≠ 0 ∧ HasStrictDerivAt Ψ D w
  injOn : InjOn Ψ {w : ℂ | 1 < ‖w‖}
  surjOn : SurjOn Ψ {w : ℂ | 1 < ‖w‖} {c | 0 < parameterEscape c}
  escape_eq : ∀ w : ℂ, 1 < ‖w‖ → parameterEscape (Ψ w) = Real.log ‖w‖

theorem exists_isInverseMap (hconn : IsPreconnected {c : ℂ | parameterEscape c = 0}) :
    ∃ Φ Ψ : ℂ → ℂ, IsInverseMap Ψ ∧ BijOn Φ {c | 0 < parameterEscape c} {w : ℂ | 1 < ‖w‖} ∧
      DifferentiableOn ℂ Φ {c | 0 < parameterEscape c} ∧
      (∀ w : ℂ, 1 < ‖w‖ → Φ (Ψ w) = w) ∧ (∀ c, 0 < parameterEscape c → Ψ (Φ c) = c) := by
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := exists_uniformization hconn
  set Ψ := Function.invFunOn Φ {c | 0 < parameterEscape c} with hΨ
  have hr : ∀ w : ℂ, 1 < ‖w‖ → 0 < parameterEscape (Ψ w) ∧ Φ (Ψ w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (h2.surjOn hw), Function.invFunOn_eq (h2.surjOn hw)⟩
  have hl : ∀ c, 0 < parameterEscape c → Ψ (Φ c) = c := fun c hc =>
    h2.injOn (hr _ (h2.mapsTo hc)).1 hc (hr _ (h2.mapsTo hc)).2
  refine ⟨Φ, Ψ, ⟨fun w hw => ?_, fun a ha b hb h => ?_, fun c hc => ⟨Φ c, h2.mapsTo hc, hl c hc⟩,
    fun w hw => ?_⟩, h2, h1, fun w hw => (hr w hw).2, hl⟩
  · obtain ⟨k1, k2⟩ := hr w hw
    have han : AnalyticAt ℂ Φ (Ψ w) := h1.analyticAt (isOpen_escaping.mem_nhds k1)
    have h := han.hasStrictDerivAt.to_local_left_inverse (g := Ψ) (h3 _ k1)
      (by filter_upwards [isOpen_escaping.mem_nhds k1] with c hc using hl c hc)
    rw [k2] at h
    exact ⟨_, inv_ne_zero (h3 _ k1), h⟩
  · rw [← (hr a ha).2, ← (hr b hb).2, h]
  · obtain ⟨k1, k2⟩ := hr w hw
    have := h4 _ k1
    rw [k2] at this
    rw [this, Real.log_exp]

variable {Ψ : ℂ → ℂ} (hΨ : IsInverseMap Ψ)
include hΨ

theorem IsInverseMap.continuousAt {w : ℂ} (hw : 1 < ‖w‖) : ContinuousAt Ψ w := by
  obtain ⟨D, -, h⟩ := hΨ.strictDeriv w hw
  exact h.hasDerivAt.continuousAt

theorem IsInverseMap.escape_pos {w : ℂ} (hw : 1 < ‖w‖) : 0 < parameterEscape (Ψ w) := by
  rw [hΨ.escape_eq w hw]; exact Real.log_pos hw

omit hΨ in
theorem norm_ray {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 < r) : ‖(r : ℂ) * e‖ = r := by
  rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem IsInverseMap.continuousOn_ray {e : ℂ} (he : ‖e‖ = 1) :
    ContinuousOn (fun r : ℝ => Ψ (r * e)) (Ioi 1) := by
  intro r hr
  have h1 : 1 < ‖(r : ℂ) * e‖ := by rw [norm_ray he hr]; exact hr
  have h2 : ContinuousAt (fun r : ℝ => (r : ℂ) * e) r := by fun_prop
  exact (ContinuousAt.comp (f := fun r : ℝ => (r : ℂ) * e) (hΨ.continuousAt h1) h2).continuousWithinAt

theorem IsInverseMap.escape_ray {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 < r) :
    parameterEscape (Ψ (r * e)) = Real.log r := by
  rw [hΨ.escape_eq _ (by rw [norm_ray he hr]; exact hr), norm_ray he hr]

/-- Rays go to infinity. -/
theorem IsInverseMap.tendsto_ray {e : ℂ} (he : ‖e‖ = 1) :
    Tendsto (fun r : ℝ => Ψ (r * e)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro R
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
    parameterEscape_continuous.continuousOn
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop M, eventually_gt_atTop 1] with r h1 h2
  by_contra h
  have h3 := hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (not_le.1 h).le))
  rw [hΨ.escape_ray he h2] at h3
  linarith

/-- The landing point of a ray does not escape. -/
theorem IsInverseMap.landing_mem {e c : ℂ} (he : ‖e‖ = 1)
    (h : Tendsto (fun r : ℝ => Ψ (r * e)) (𝓝[>] 1) (𝓝 c)) : parameterEscape c = 0 := by
  have h1 := (parameterEscape_continuous.tendsto c).comp h
  have h2 : Tendsto Real.log (𝓝[>] 1) (𝓝 (Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
  rw [Real.log_one] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr using (hΨ.escape_ray he hr).symm

/-- Two rays together with a common landing point. -/
def rayPair (Ψ : ℂ → ℂ) (e₁ e₂ c : ℂ) : Set ℂ :=
  insert c ((fun r : ℝ => Ψ (r * e₁)) '' Ioi 1 ∪ (fun r : ℝ => Ψ (r * e₂)) '' Ioi 1)

/-- A landing ray together with its landing point is closed. -/
theorem IsInverseMap.isClosed_ray {e c : ℂ} (he : ‖e‖ = 1)
    (h : Tendsto (fun r : ℝ => Ψ (r * e)) (𝓝[>] 1) (𝓝 c)) :
    IsClosed (insert c ((fun r : ℝ => Ψ (r * e)) '' Ioi 1)) := by
  set p : ℝ → ℂ := fun r => Ψ (r * e) with hp
  refine isClosed_of_closure_subset fun z hz => ?_
  by_contra hzn
  have hzc : z ≠ c := fun h' => hzn (Or.inl h')
  -- parameters close to `1` stay near `c`
  obtain ⟨A, B, hA, hB, hzA, hcB, hAB⟩ := t2_separation hzc
  obtain ⟨s, hs1, hs⟩ : ∃ s > (1 : ℝ), ∀ r ∈ Ioo 1 s, p r ∈ B := by
    have h1 := h.eventually (hB.mem_nhds hcB)
    obtain ⟨s, hs1, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    exact ⟨s, hs1, hs⟩
  -- large parameters leave a neighborhood of `z`
  have hfar : ∀ᶠ y in Bornology.cobounded ℂ, y ∉ Metric.ball z 1 :=
    Bornology.isBounded_def.1 Metric.isBounded_ball
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hΨ.tendsto_ray he).eventually hfar)
  have hK : IsCompact (p '' Icc s (max S s)) :=
    isCompact_Icc.image_of_continuousOn ((hΨ.continuousOn_ray he).mono fun r hr =>
      hs1.trans_le hr.1)
  have hzK : z ∉ p '' Icc s (max S s) := by
    rintro ⟨r, hr, rfl⟩
    exact hzn (Or.inr ⟨r, hs1.trans_le hr.1, rfl⟩)
  have hmem : A ∩ Metric.ball z 1 ∩ (p '' Icc s (max S s))ᶜ ∈ 𝓝 z :=
    inter_mem (inter_mem (hA.mem_nhds hzA) (Metric.ball_mem_nhds z one_pos))
      (hK.isClosed.isOpen_compl.mem_nhds hzK)
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := mem_closure_iff_nhds.1 hz _ hmem
  rcases hy4 with rfl | ⟨r, hr, rfl⟩
  · exact Set.disjoint_left.1 hAB hy1 hcB
  · rcases lt_or_ge r s with hrs | hrs
    · exact Set.disjoint_left.1 hAB hy1 (hs r ⟨hr, hrs⟩)
    · rcases le_total r S with hrS | hrS
      · exact hy3 ⟨r, ⟨hrs, hrS.trans (le_max_left _ _)⟩, rfl⟩
      · exact hS r hrS hy2

theorem IsInverseMap.isClosed_rayPair {e₁ e₂ c : ℂ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁ : Tendsto (fun r : ℝ => Ψ (r * e₁)) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (fun r : ℝ => Ψ (r * e₂)) (𝓝[>] 1) (𝓝 c)) :
    IsClosed (rayPair Ψ e₁ e₂ c) := by
  have h := (hΨ.isClosed_ray he₁ h₁).union (hΨ.isClosed_ray he₂ h₂)
  have h' : rayPair Ψ e₁ e₂ c = insert c ((fun r : ℝ => Ψ (r * e₁)) '' Ioi 1) ∪
      insert c ((fun r : ℝ => Ψ (r * e₂)) '' Ioi 1) := by
    rw [rayPair]; ext z; simp only [mem_insert_iff, mem_union]; tauto
  rwa [h']

end

section

theorem norm_log_le {k : ℂ} (h : ‖k - 1‖ ≤ 1 / 4) : ‖Complex.log k‖ ≤ 3 / 8 := by
  have h1 := Complex.norm_log_one_add_half_le_self (z := k - 1) (by linarith)
  rw [add_sub_cancel] at h1
  linarith

theorem mem_slitPlane_near {k : ℂ} (h : ‖k - 1‖ ≤ 1 / 4) : k ∈ Complex.slitPlane :=
  mem_slitPlane_of_near_one (h.trans_lt (by norm_num))

variable {Ψ : ℂ → ℂ} (hΨ : IsInverseMap Ψ)
include hΨ

/-- Points on the two sides of the first ray, close to it, are separated by the pair of rays:
the winding of the pair between them is one. -/
theorem IsInverseMap.not_hasLog {e₁ e₂ c : ℂ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hne : e₁ ≠ e₂)
    (h₁ : Tendsto (fun r : ℝ => Ψ (r * e₁)) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (fun r : ℝ => Ψ (r * e₂)) (𝓝[>] 1) (𝓝 c)) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → ¬ HasLog (rayPair Ψ e₁ e₂ c)
      fun z => (z - Ψ ((2 - δ * Complex.I) * e₁)) / (z - Ψ ((2 + δ * Complex.I) * e₁)) := by
  have he0 : e₁ ≠ 0 := norm_pos_iff.1 (by rw [he₁]; exact one_pos)
  have hx1 : 1 < ‖(2 : ℂ) * e₁‖ := by rw [norm_mul, he₁]; norm_num
  obtain ⟨D, hD0, hD⟩ := hΨ.strictDeriv _ hx1
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD0
  -- linear approximation near `2 * e₁`
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ∀ w ∈ Metric.ball (2 * e₁) ρ, ∀ w' ∈ Metric.ball (2 * e₁) ρ,
      ‖Ψ w - Ψ w' - D * (w - w')‖ ≤ ‖D‖ / 4 * ‖w - w'‖ := by
    have h := hD.hasStrictFDerivAt.isLittleO.def (c := ‖D‖ / 4) (by positivity)
    obtain ⟨V, hV, hV'⟩ := mem_nhds_prod_iff.1 h |>.imp fun V h => h
    obtain ⟨V', hV1, hV2⟩ := hV'
    obtain ⟨ρ, hρ0, hρ⟩ := Metric.mem_nhds_iff.1 (inter_mem hV hV1)
    refine ⟨ρ, hρ0, fun w hw w' hw' => ?_⟩
    have := hV2 (mk_mem_prod (hρ hw).1 (hρ hw').2)
    simpa [mul_comm] using this
  have hee : 0 < ‖e₁ - e₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set η := min (min ρ ‖e₁ - e₂‖) 1 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηρ : η < ρ := by
    have : min (min ρ ‖e₁ - e₂‖) 1 ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hηe : η < ‖e₁ - e₂‖ := by
    have : min (min ρ ‖e₁ - e₂‖) 1 ≤ ‖e₁ - e₂‖ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hη1 : η ≤ 1 / 2 := by
    have : min (min ρ ‖e₁ - e₂‖) 1 ≤ 1 := min_le_right _ _
    linarith
  have hray2 : ∀ r : ℝ, 1 < r → η ≤ ‖(r : ℂ) * e₂ - 2 * e₁‖ := by
    intro r hr
    by_contra hcon
    have hcon := not_le.1 hcon
    have k1 : |r - 2| ≤ ‖(r : ℂ) * e₂ - 2 * e₁‖ := by
      have := abs_norm_sub_norm_le ((r : ℂ) * e₂) (2 * e₁)
      rwa [norm_ray he₂ hr, norm_mul, he₁, mul_one, Complex.norm_ofNat] at this
    have k2 : ‖(2 : ℂ) * (e₁ - e₂)‖ ≤ ‖(r : ℂ) * e₂ - 2 * e₁‖ + ‖((r - 2 : ℝ) : ℂ) * e₂‖ := by
      have : (2 : ℂ) * (e₁ - e₂) = -((r : ℂ) * e₂ - 2 * e₁) + ((r - 2 : ℝ) : ℂ) * e₂ := by
        push_cast; ring
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    rw [norm_mul, norm_mul, he₂, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at k2
    linarith
  set x := Ψ (2 * e₁) with hx
  -- the part of the pair away from `x`
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, Metric.ball x d ⊆ Ψ '' Metric.ball (2 * e₁) η := by
    have h : Ψ '' Metric.ball (2 * e₁) η ∈ 𝓝 x := by
      rw [hx, ← hD.map_nhds_eq hD0]
      exact image_mem_map (Metric.ball_mem_nhds _ hη0)
    exact Metric.mem_nhds_iff.1 h
  have hbig : ∀ w ∈ Metric.ball (2 * e₁) η, 1 < ‖w‖ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := norm_sub_norm_le (2 * e₁) w
    rw [norm_sub_rev, norm_mul, he₁, mul_one, Complex.norm_ofNat] at h
    linarith
  set O : Set ℂ := insert c ((fun r : ℝ => Ψ (r * e₁)) '' (Ioc 1 (2 - η) ∪ Ici (2 + η)) ∪
    (fun r : ℝ => Ψ (r * e₂)) '' Ioi 1) with hO
  have hOd : ∀ z ∈ O, d ≤ ‖z - x‖ := by
    intro z hz
    by_contra hcon
    obtain ⟨w, hw, rfl⟩ := hd (show z ∈ Metric.ball x d by
      rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 hcon)
    have hw1 := hbig w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rcases hz with h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · have := hΨ.escape_pos hw1
      rw [h, hΨ.landing_mem he₁ h₁] at this
      exact lt_irrefl _ this
    · have hr1 : 1 < r := hr.elim (fun h => h.1) (fun h => by linarith [mem_Ici.1 h])
      have h' := hΨ.injOn (show 1 < ‖(r : ℂ) * e₁‖ by rw [norm_ray he₁ hr1]; exact hr1) hw1 h
      rw [← h', ← sub_mul, norm_mul, he₁, mul_one] at hw
      have h2 : ‖(r : ℂ) - 2‖ = |r - 2| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
      rw [h2, abs_lt] at hw
      rcases hr with hr | hr
      · linarith [hr.2]
      · linarith [mem_Ici.1 hr]
    · have hr1 : 1 < r := hr
      have h' := hΨ.injOn (show 1 < ‖(r : ℂ) * e₂‖ by rw [norm_ray he₂ hr1]; exact hr1) hw1 h
      rw [← h'] at hw
      linarith [hray2 r hr1]
  -- choose the size of the displacement
  have hcont : ∀ s : ℂ, Tendsto (fun δ : ℝ => Ψ ((2 + δ * s) * e₁)) (𝓝 0) (𝓝 x) := by
    intro s
    have k1 : Tendsto (fun δ : ℝ => (2 + (δ : ℂ) * s) * e₁) (𝓝 0) (𝓝 (2 * e₁)) := by
      have : Continuous fun δ : ℝ => (2 + (δ : ℂ) * s) * e₁ := by fun_prop
      simpa using this.tendsto 0
    exact (hΨ.continuousAt hx1).tendsto.comp k1
  have hsmall : ∀ᶠ δ : ℝ in 𝓝 0, ‖Ψ ((2 + δ * Complex.I) * e₁) - x‖ < d / 10 ∧
      ‖Ψ ((2 - δ * Complex.I) * e₁) - x‖ < d / 10 := by
    have k1 := (hcont Complex.I).eventually (Metric.ball_mem_nhds x (by positivity : 0 < d / 10))
    have k2 := (hcont (-Complex.I)).eventually
      (Metric.ball_mem_nhds x (by positivity : 0 < d / 10))
    filter_upwards [k1, k2] with δ k1 k2
    rw [mul_neg, ← sub_eq_add_neg] at k2
    exact ⟨by rwa [← dist_eq_norm], by rwa [← dist_eq_norm]⟩
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.mem_nhds_iff.1 hsmall
  refine ⟨min δ₁ η, lt_min hδ₁ hη0, fun δ hδ0 hδ hlog => ?_⟩
  obtain ⟨ha, hb⟩ := hδ₁' (show δ ∈ Metric.ball 0 δ₁ by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hδ0.le]; exact hδ.trans_le (min_le_left _ _))
  have hδη : δ < η := hδ.trans_le (min_le_right _ _)
  set a := Ψ ((2 + δ * Complex.I) * e₁) with ha'
  set b := Ψ ((2 - δ * Complex.I) * e₁) with hb'
  obtain ⟨l, hl1, hl2, hl3⟩ := hlog
  -- away from `x` the quotient is close to one
  have hOne : ∀ z ∈ O, z - a ≠ 0 ∧ ‖(z - b) / (z - a) - 1‖ ≤ 1 / 4 := by
    intro z hz
    have k1 := hOd z hz
    have k2 : 9 / 10 * d ≤ ‖z - a‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub z a x
      linarith
    have k3 : 0 < ‖z - a‖ := by linarith
    have k4 : z - a ≠ 0 := norm_pos_iff.1 k3
    refine ⟨k4, ?_⟩
    have k5 : (z - b) / (z - a) - 1 = (a - b) / (z - a) := by field_simp; ring
    rw [k5, norm_div, div_le_iff₀ k3]
    have k6 := norm_sub_le_norm_sub_add_norm_sub a x b
    rw [norm_sub_rev x b] at k6
    linarith
  have hOΓ : O ⊆ rayPair Ψ e₁ e₂ c := by
    refine insert_subset_insert (union_subset_union (image_mono ?_) subset_rfl)
    rintro r (hr | hr)
    · exact hr.1
    · exact lt_of_lt_of_le (by linarith) (mem_Ici.1 hr)
  -- on unbounded connected pieces away from `x` the logarithm is the principal one
  have hpiece : ∀ T ⊆ O, IsPreconnected T → ∀ e : ℂ, ‖e‖ = 1 →
      (∀ᶠ r : ℝ in atTop, Ψ (r * e) ∈ T) → ∀ z ∈ T, ‖l z‖ ≤ 3 / 8 := by
    intro T hTO hT e he hev z hz
    have k1 : ContinuousOn (fun z => l z - Complex.log ((z - b) / (z - a))) T := by
      refine (hl1.mono (hTO.trans hOΓ)).sub (ContinuousOn.clog ?_ fun z hz =>
        mem_slitPlane_near (hOne z (hTO hz)).2)
      exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
        fun z hz => (hOne z (hTO hz)).1
    have k2 : ∀ z ∈ T, Complex.exp (l z - Complex.log ((z - b) / (z - a))) = 1 := by
      intro z hz
      have k3 := Complex.slitPlane_ne_zero (mem_slitPlane_near (hOne z (hTO hz)).2)
      rw [Complex.exp_sub, hl2 z (hOΓ (hTO hz)), Complex.exp_log k3, div_self k3]
    have k4 : Tendsto (fun r : ℝ => l (Ψ (r * e))) atTop (𝓝 0) := by
      refine hl3.comp (tendsto_inf.2 ⟨hΨ.tendsto_ray he, tendsto_principal.2 ?_⟩)
      exact hev.mono fun r hr => hOΓ (hTO hr)
    have k5 : ∀ᶠ r : ℝ in atTop, ‖l (Ψ (r * e))‖ < 1 := by
      have := k4.norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨r, hr1, hr2⟩ := (hev.and k5).exists
    have k6 := norm_log_le (hOne _ (hTO hr1)).2
    have k7 : l (Ψ (r * e)) - Complex.log ((Ψ (r * e) - b) / (Ψ (r * e) - a)) = 0 := by
      refine eq_zero_of_exp_eq_one (k2 _ hr1) ?_
      have := norm_sub_le (l (Ψ (r * e))) (Complex.log ((Ψ (r * e) - b) / (Ψ (r * e) - a)))
      linarith [Real.two_le_pi]
    have k8 := eq_of_exp_eq_one hT k1 k2 hz hr1
    rw [k7] at k8
    rw [sub_eq_zero.1 k8]
    exact norm_log_le (hOne z (hTO hz)).2
  have hp1 := hΨ.continuousOn_ray he₁
  have hp2 := hΨ.continuousOn_ray he₂
  have hright : ‖l (Ψ (((2 + η : ℝ) : ℂ) * e₁))‖ ≤ 3 / 8 := by
    refine hpiece ((fun r : ℝ => Ψ (r * e₁)) '' Ici (2 + η))
      (fun z hz => Or.inr (Or.inl (image_mono subset_union_right hz)))
      (isPreconnected_Ici.image _ (hp1.mono fun r hr => lt_of_lt_of_le (by linarith)
        (mem_Ici.1 hr))) e₁ he₁ ?_ _ (mem_image_of_mem _ (mem_Ici.2 le_rfl))
    filter_upwards [eventually_ge_atTop (2 + η)] with r hr using mem_image_of_mem _ hr
  have hleft : ‖l (Ψ (((2 - η : ℝ) : ℂ) * e₁))‖ ≤ 3 / 8 := by
    have k1 : IsPreconnected (insert c ((fun r : ℝ => Ψ (r * e₁)) '' Ioc 1 (2 - η))) := by
      refine (isPreconnected_Ioc.image _ (hp1.mono fun r hr => hr.1)).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      refine mem_closure_of_tendsto h₁ ?_
      filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 - η by linarith)] with r hr
        using mem_image_of_mem _ hr
    have k2 : IsPreconnected (insert c ((fun r : ℝ => Ψ (r * e₂)) '' Ioi 1)) := by
      refine (isPreconnected_Ioi.image _ hp2).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      refine mem_closure_of_tendsto h₂ ?_
      filter_upwards [self_mem_nhdsWithin] with r hr using mem_image_of_mem _ hr
    refine hpiece _ ?_ (k1.union c (mem_insert _ _) (mem_insert _ _) k2) e₂ he₂ ?_ _
      (Or.inl (Or.inr (mem_image_of_mem _ ⟨by linarith, le_rfl⟩)))
    · rintro z ((rfl | hz) | (rfl | hz))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (image_mono subset_union_left hz))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hz)
    · filter_upwards [eventually_gt_atTop 1] with r hr
      exact Or.inr (Or.inr (mem_image_of_mem _ hr))
  -- across `x` compare with an explicit logarithm
  have hηρ' : δ < ρ := hδη.trans hηρ
  have hδn : ‖(δ : ℂ) * Complex.I‖ = δ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have hwa : (2 + δ * Complex.I) * e₁ ∈ Metric.ball (2 * e₁) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, add_sub_cancel_left, norm_mul, he₁, mul_one, hδn]
    exact hηρ'
  have hwb : (2 - δ * Complex.I) * e₁ ∈ Metric.ball (2 * e₁) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, sub_sub_cancel_left, norm_mul, he₁, mul_one,
      norm_neg, hδn]
    exact hηρ'
  have hquot : ∀ w' ∈ Metric.ball (2 * e₁) ρ, ∀ w ∈ Metric.ball (2 * e₁) ρ, w - w' ≠ 0 →
      ‖(Ψ w - Ψ w') / (D * (w - w')) - 1‖ ≤ 1 / 4 := by
    intro w' hw' w hw h0
    have k1 := hρ w hw w' hw'
    have k2 : D * (w - w') ≠ 0 := mul_ne_zero hD0 h0
    rw [div_sub_one k2, norm_div, div_le_iff₀ (norm_pos_iff.2 k2), norm_mul]
    linarith
  set ka : ℝ → ℂ := fun t => (Ψ (t * e₁) - a) / (D * (t * e₁ - (2 + δ * Complex.I) * e₁)) with hka
  set kb : ℝ → ℂ := fun t => (Ψ (t * e₁) - b) / (D * (t * e₁ - (2 - δ * Complex.I) * e₁)) with hkb
  have hzb : ∀ t : ℝ, ((t - 2 : ℝ) : ℂ) + δ * Complex.I ∈ Complex.slitPlane := fun t =>
    Or.inr (by simpa using hδ0.ne')
  have hza : ∀ t : ℝ, ((t - 2 : ℝ) : ℂ) - δ * Complex.I ∈ Complex.slitPlane := fun t =>
    Or.inr (by simpa using hδ0.ne')
  have ewa : ∀ t : ℝ, (t : ℂ) * e₁ - (2 + δ * Complex.I) * e₁ =
      (((t - 2 : ℝ) : ℂ) - δ * Complex.I) * e₁ := fun t => by push_cast; ring
  have ewb : ∀ t : ℝ, (t : ℂ) * e₁ - (2 - δ * Complex.I) * e₁ =
      (((t - 2 : ℝ) : ℂ) + δ * Complex.I) * e₁ := fun t => by push_cast; ring
  have hwt : ∀ t ∈ Icc (2 - η) (2 + η), (t : ℂ) * e₁ ∈ Metric.ball (2 * e₁) ρ := by
    intro t ht
    have k1 : (t : ℂ) * e₁ - 2 * e₁ = ((t - 2 : ℝ) : ℂ) * e₁ := by push_cast; ring
    rw [Metric.mem_ball, dist_eq_norm, k1, norm_mul, he₁, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hηρ
  have hka1 : ∀ t ∈ Icc (2 - η) (2 + η), ‖ka t - 1‖ ≤ 1 / 4 := fun t ht =>
    hquot _ hwa _ (hwt t ht) (by
      rw [ewa]; exact mul_ne_zero (Complex.slitPlane_ne_zero (hza t)) he0)
  have hkb1 : ∀ t ∈ Icc (2 - η) (2 + η), ‖kb t - 1‖ ≤ 1 / 4 := fun t ht =>
    hquot _ hwb _ (hwt t ht) (by
      rw [ewb]; exact mul_ne_zero (Complex.slitPlane_ne_zero (hzb t)) he0)
  have hw1 : ∀ t ∈ Icc (2 - η) (2 + η), t ∈ Ioi (1 : ℝ) := fun t ht =>
    lt_of_lt_of_le (by linarith) ht.1
  have hpc : ContinuousOn (fun t : ℝ => Ψ (t * e₁)) (Icc (2 - η) (2 + η)) := hp1.mono hw1
  have hkac : ContinuousOn ka (Icc (2 - η) (2 + η)) := by
    refine (hpc.sub continuousOn_const).div (by fun_prop) fun t _ => ?_
    rw [ewa]
    exact mul_ne_zero hD0 (mul_ne_zero (Complex.slitPlane_ne_zero (hza t)) he0)
  have hkbc : ContinuousOn kb (Icc (2 - η) (2 + η)) := by
    refine (hpc.sub continuousOn_const).div (by fun_prop) fun t _ => ?_
    rw [ewb]
    exact mul_ne_zero hD0 (mul_ne_zero (Complex.slitPlane_ne_zero (hzb t)) he0)
  set lam : ℝ → ℂ := fun t => Complex.log (((t - 2 : ℝ) : ℂ) + δ * Complex.I) +
    Complex.log (kb t) - (Complex.log (((t - 2 : ℝ) : ℂ) - δ * Complex.I) +
      Complex.log (ka t)) with hlam
  have hlamc : ContinuousOn lam (Icc (2 - η) (2 + η)) := by
    refine ((ContinuousOn.clog (by fun_prop) fun t _ => hzb t).add
      (hkbc.clog fun t ht => mem_slitPlane_near (hkb1 t ht))).sub
      ((ContinuousOn.clog (by fun_prop) fun t _ => hza t).add
      (hkac.clog fun t ht => mem_slitPlane_near (hka1 t ht)))
  have hrayΓ : ∀ t ∈ Icc (2 - η) (2 + η), Ψ (t * e₁) ∈ rayPair Ψ e₁ e₂ c := fun t ht =>
    Or.inr (Or.inl (mem_image_of_mem _ (hw1 t ht)))
  have hexp : ∀ t ∈ Icc (2 - η) (2 + η), Complex.exp (l (Ψ (t * e₁)) - lam t) = 1 := by
    intro t ht
    have k1 := Complex.slitPlane_ne_zero (hza t)
    have k2 := Complex.slitPlane_ne_zero (hzb t)
    have k3 := Complex.slitPlane_ne_zero (mem_slitPlane_near (hka1 t ht))
    have k4 := Complex.slitPlane_ne_zero (mem_slitPlane_near (hkb1 t ht))
    have e1 : Complex.exp (lam t) = (Ψ (t * e₁) - b) / (Ψ (t * e₁) - a) := by
      simp only [hlam]
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log k1,
        Complex.exp_log k2, Complex.exp_log k3, Complex.exp_log k4]
      have k5 : Ψ (t * e₁) - a ≠ 0 := by
        intro h; exact k3 (by simp only [hka, h, zero_div])
      simp only [hka, hkb, ewa, ewb]
      field_simp
    rw [Complex.exp_sub, e1, hl2 _ (hrayΓ t ht)]
    have h := Complex.exp_ne_zero (lam t)
    rw [e1] at h
    exact div_self h
  have hec : ContinuousOn (fun t : ℝ => l (Ψ (t * e₁)) - lam t) (Icc (2 - η) (2 + η)) :=
    (hl1.comp hpc hrayΓ).sub hlamc
  have hLm : (2 - η) ∈ Icc (2 - η) (2 + η) := ⟨le_rfl, by linarith⟩
  have hRm : (2 + η) ∈ Icc (2 - η) (2 + η) := ⟨by linarith, le_rfl⟩
  have him : ∀ t ∈ Icc (2 - η) (2 + η), |(lam t).im -
      ((((t - 2 : ℝ) : ℂ) + δ * Complex.I).arg - (((t - 2 : ℝ) : ℂ) - δ * Complex.I).arg)| ≤
        3 / 4 := by
    intro t ht
    have k1 := (Complex.abs_im_le_norm _).trans (norm_log_le (hka1 t ht))
    have k2 := (Complex.abs_im_le_norm _).trans (norm_log_le (hkb1 t ht))
    simp only [hlam, Complex.sub_im, Complex.add_im, Complex.log_im] at k1 k2 ⊢
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hpi := Real.two_le_pi
  -- at the right end the difference vanishes
  have hR : l (Ψ (((2 + η : ℝ) : ℂ) * e₁)) - lam (2 + η) = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hexp _ hRm)
    have k1 := him _ hRm
    have k2 := (Complex.abs_im_le_norm _).trans hright
    have k3 : |(((2 + η - 2 : ℝ) : ℂ) + δ * Complex.I).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hη0))
    have k4 : |(((2 + η - 2 : ℝ) : ℂ) - δ * Complex.I).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hη0))
    have k5 := congrArg Complex.im hn
    have k6 : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = n * (2 * Real.pi) := by simp
    rw [k6, Complex.sub_im] at k5
    rw [abs_le] at k1 k2
    rw [abs_lt] at k3 k4
    have k7 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← k5, abs_lt]
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at k7
    have k8 : |(n : ℝ)| < 1 := by
      by_contra h
      nlinarith [not_lt.1 h]
    have k9 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast k8)
    rw [hn, k9]; simp
  -- at the left end it does not
  have hL : l (Ψ (((2 - η : ℝ) : ℂ) * e₁)) - lam (2 - η) = 0 := by
    rw [← hR]
    exact eq_of_exp_eq_one isPreconnected_Icc hec hexp hLm hRm
  have k1 := him _ hLm
  have k2 := (Complex.abs_im_le_norm _).trans hleft
  have k3 : Real.pi / 2 ≤ (((2 - η - 2 : ℝ) : ℂ) + δ * Complex.I).arg := by
    have h1 : ¬ |(((2 - η - 2 : ℝ) : ℂ) + δ * Complex.I).arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]
      rintro (h | h)
      · have : 0 < 2 - η - 2 := by simpa using h
        linarith
      · exact Complex.slitPlane_ne_zero (hzb _) h
    rwa [abs_of_nonneg (Complex.arg_nonneg_iff.2 (by simpa using hδ0.le)), not_lt] at h1
  have k4 : (((2 - η - 2 : ℝ) : ℂ) - δ * Complex.I).arg ≤ -(Real.pi / 2) := by
    have h1 : ¬ |(((2 - η - 2 : ℝ) : ℂ) - δ * Complex.I).arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]
      rintro (h | h)
      · have : 0 < 2 - η - 2 := by simpa using h
        linarith
      · exact Complex.slitPlane_ne_zero (hza _) h
    rw [abs_of_neg (Complex.arg_neg_iff.2 (by simpa using hδ0)), not_lt] at h1
    linarith
  have k5 := congrArg Complex.im (sub_eq_zero.1 hL)
  rw [k5] at k2
  rw [abs_le] at k1 k2
  linarith [k1.1, k2.2]

end

section

/-- The points of angle between `α` and `β`, measured from the direction `e`. -/
def sector (Ψ : ℂ → ℂ) (e : ℂ) (α β : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => Ψ (p.1 * (e * Complex.exp (p.2 * Complex.I)))) '' (Ioi 1 ×ˢ Ioo α β)

theorem angle_eq {σ τ : ℝ} (h : Complex.exp (σ * Complex.I) = Complex.exp (τ * Complex.I))
    (h' : |σ - τ| < 2 * Real.pi) : σ = τ := by
  have h1 : Complex.exp (((σ - τ : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have h2 := eq_zero_of_exp_eq_one h1 (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact h')
  have h3 := (mul_eq_zero.1 h2).resolve_right Complex.I_ne_zero
  exact sub_eq_zero.1 (by exact_mod_cast h3)

theorem norm_rotate {e : ℂ} (he : ‖e‖ = 1) (σ : ℝ) : ‖e * Complex.exp (σ * Complex.I)‖ = 1 := by
  rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]

variable {Ψ : ℂ → ℂ} (hΨ : IsInverseMap Ψ)
include hΨ

theorem IsInverseMap.isPreconnected_sector {e : ℂ} (he : ‖e‖ = 1) (α β : ℝ) :
    IsPreconnected (sector Ψ e α β) := by
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ ?_
  rintro ⟨r, σ⟩ ⟨hr, -⟩
  have h1 : 1 < ‖(r : ℂ) * (e * Complex.exp (σ * Complex.I))‖ := by
    rw [norm_ray (norm_rotate he σ) hr]; exact hr
  have h2 : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) * (e * Complex.exp (p.2 * Complex.I)))
      (r, σ) := by fun_prop
  exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) * (e * Complex.exp (p.2 * Complex.I)))
    (x := (r, σ)) (hΨ.continuousAt h1) h2).continuousWithinAt

theorem IsInverseMap.sector_ne_ray {e : ℂ} (he : ‖e‖ = 1) {σ τ r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    (h0 : σ ≠ τ) (h' : |σ - τ| < 2 * Real.pi) :
    Ψ (r * (e * Complex.exp (σ * Complex.I))) ≠ Ψ (s * (e * Complex.exp (τ * Complex.I))) := by
  intro h
  have k1 : ‖(r : ℂ) * (e * Complex.exp (σ * Complex.I))‖ = r := norm_ray (norm_rotate he σ) hr
  have k2 : ‖(s : ℂ) * (e * Complex.exp (τ * Complex.I))‖ = s := norm_ray (norm_rotate he τ) hs
  have k3 := hΨ.injOn (show 1 < ‖_‖ by rw [k1]; exact hr) (show 1 < ‖_‖ by rw [k2]; exact hs) h
  have k4 : r = s := by rw [← k1, k3, k2]
  subst k4
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  have he0 : e ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  exact h0 (angle_eq (mul_left_cancel₀ he0 (mul_left_cancel₀ hr0 k3)) h')

/-- **Two rays that land at one point separate the plane.**  The two open pieces contain the two
sectors between the rays. -/
theorem IsInverseMap.rays_separate {e c : ℂ} (he : ‖e‖ = 1) {τ : ℝ} (h0 : 0 < τ)
    (h1 : τ < 2 * Real.pi)
    (hl₁ : Tendsto (fun r : ℝ => Ψ (r * e)) (𝓝[>] 1) (𝓝 c))
    (hl₂ : Tendsto (fun r : ℝ => Ψ (r * (e * Complex.exp (τ * Complex.I)))) (𝓝[>] 1) (𝓝 c)) :
    ∃ O₁ O₂ : Set ℂ, IsOpen O₁ ∧ IsOpen O₂ ∧ Disjoint O₁ O₂ ∧
      O₁ ∪ O₂ = (rayPair Ψ e (e * Complex.exp (τ * Complex.I)) c)ᶜ ∧
      sector Ψ e 0 τ ⊆ O₁ ∧ sector Ψ e τ (2 * Real.pi) ⊆ O₂ := by
  set e₂ := e * Complex.exp (τ * Complex.I) with he₂
  have he₂' : ‖e₂‖ = 1 := norm_rotate he τ
  set Γ := rayPair Ψ e e₂ c with hΓ
  have hΓc : IsClosed Γ := hΨ.isClosed_rayPair he he₂' hl₁ hl₂
  have hc := hΨ.landing_mem he hl₁
  have hne : e ≠ e₂ := by
    intro h
    have he0 : e ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
    have k1 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = Complex.exp (τ * Complex.I) := by
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      exact mul_left_cancel₀ he0 (by rw [mul_one]; exact h)
    have := angle_eq k1 (by rw [zero_sub, abs_neg, abs_of_pos h0]; exact h1)
    exact h0.ne this
  -- the sectors miss the rays
  have hmiss : ∀ σ : ℝ, 0 < σ → σ < 2 * Real.pi → σ ≠ τ → ∀ r : ℝ, 1 < r →
      Ψ (r * (e * Complex.exp (σ * Complex.I))) ∉ Γ := by
    intro σ hσ0 hσ1 hστ r hr hmem
    rcases hmem with h | ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    · have k1 := hΨ.escape_ray (norm_rotate he σ) hr
      rw [h, hc] at k1
      exact (Real.log_pos hr).ne k1
    · have k1 : (fun r : ℝ => Ψ (r * e)) s =
          Ψ (s * (e * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) := by simp
      rw [k1] at h
      exact hΨ.sector_ne_ray he hr hs hσ0.ne' (by rw [sub_zero, abs_of_pos hσ0]; exact hσ1) h.symm
    · exact hΨ.sector_ne_ray he hr hs hστ (by rw [abs_lt]; constructor <;> linarith) h.symm
  have hS₁ : sector Ψ e 0 τ ⊆ Γᶜ := by
    rintro _ ⟨⟨r, σ⟩, ⟨hr, hσ⟩, rfl⟩
    exact hmiss σ hσ.1 (hσ.2.trans h1) hσ.2.ne r hr
  have hS₂ : sector Ψ e τ (2 * Real.pi) ⊆ Γᶜ := by
    rintro _ ⟨⟨r, σ⟩, ⟨hr, hσ⟩, rfl⟩
    exact hmiss σ (h0.trans hσ.1) hσ.2 hσ.1.ne' r hr
  -- close points on the two sides of the first ray
  obtain ⟨δ₀, hδ₀, hδ⟩ := hΨ.not_hasLog he he₂' hne hl₁ hl₂
  obtain ⟨δ, hδ0, hδ1, hθ1, hθ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      ((2 : ℂ) + δ * Complex.I).arg < τ ∧ ((2 : ℂ) + δ * Complex.I).arg < 2 * Real.pi - τ := by
    have k1 : Tendsto (fun δ : ℝ => ((2 : ℂ) + δ * Complex.I).arg) (𝓝 0) (𝓝 0) := by
      have k2 : Tendsto (fun δ : ℝ => (2 : ℂ) + δ * Complex.I) (𝓝 0) (𝓝 2) := by
        have : Continuous fun δ : ℝ => (2 : ℂ) + δ * Complex.I := by fun_prop
        simpa using this.tendsto 0
      have k3 := (Complex.continuousAt_arg (x := 2) (Or.inl (by norm_num))).tendsto.comp k2
      have k4 : (2 : ℂ).arg = 0 := by
        have := Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        simpa using this
      rwa [k4] at k3
    have k5 := (k1.eventually (gt_mem_nhds h0)).and
      (k1.eventually (gt_mem_nhds (by linarith : 0 < 2 * Real.pi - τ)))
    obtain ⟨δ, k6, k7, k8⟩ := (((k5.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hδ₀)).exists : ∃ δ : ℝ, (_ ∧ _) ∧ δ ∈ Ioo 0 δ₀)
    exact ⟨δ, k7, k8, k6.1, k6.2⟩
  set θ := ((2 : ℂ) + δ * Complex.I).arg with hθ
  set R := ‖(2 : ℂ) + δ * Complex.I‖ with hR
  have hR1 : 1 < R := by
    have := Complex.abs_re_le_norm ((2 : ℂ) + δ * Complex.I)
    simp at this
    linarith
  have hθ0 : 0 < θ := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by simpa using hδ0.le)) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    simp at this
    exact hδ0.ne' this
  have hpolar : (R : ℂ) * Complex.exp (θ * Complex.I) = 2 + δ * Complex.I :=
    Complex.norm_mul_exp_arg_mul_I _
  have hpolar' : (R : ℂ) * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
      2 - δ * Complex.I := by
    have k1 := congrArg (starRingEnd ℂ) hpolar
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat] at k1
    have k2 : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
        θ * -Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [k2, Complex.exp_periodic, k1]
    ring
  have ha : Ψ ((2 + δ * Complex.I) * e) ∈ sector Ψ e 0 τ := by
    refine ⟨(R, θ), ⟨hR1, hθ0, hθ1⟩, ?_⟩
    change Ψ (R * (e * Complex.exp (θ * Complex.I))) = _
    rw [← hpolar]; ring_nf
  have hb : Ψ ((2 - δ * Complex.I) * e) ∈ sector Ψ e τ (2 * Real.pi) := by
    refine ⟨(R, 2 * Real.pi - θ), ⟨hR1, by linarith, by linarith⟩, ?_⟩
    change Ψ (R * (e * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I))) = _
    rw [← hpolar']; ring_nf
  -- the component of the first sector
  set a := Ψ ((2 + δ * Complex.I) * e) with ha'
  set O₁ := connectedComponentIn Γᶜ a with hO₁
  have hO₁o : IsOpen O₁ := hΓc.isOpen_compl.connectedComponentIn
  have hsub₁ : sector Ψ e 0 τ ⊆ O₁ :=
    (hΨ.isPreconnected_sector he _ _).subset_connectedComponentIn ha hS₁
  have hdisj : Disjoint (sector Ψ e τ (2 * Real.pi)) O₁ := by
    rw [Set.disjoint_left]
    intro y hy hyO
    have k1 : sector Ψ e τ (2 * Real.pi) ⊆ O₁ := by
      have := (hΨ.isPreconnected_sector he τ (2 * Real.pi)).subset_connectedComponentIn hy hS₂
      rwa [← connectedComponentIn_eq hyO] at this
    refine hδ δ hδ0 hδ1 (hasLog_of_component hΓc isPreconnected_connectedComponentIn ?_
      (hsub₁ ha) (k1 hb))
    exact Set.disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz
  refine ⟨O₁, Γᶜ \ O₁, hO₁o, ?_, disjoint_sdiff_right, ?_, hsub₁, fun y hy =>
    ⟨hS₂ hy, Set.disjoint_left.1 hdisj hy⟩⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hyO⟩
    have k1 : connectedComponentIn Γᶜ y ∈ 𝓝 y :=
      hΓc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)
    filter_upwards [k1] with z hz
    refine ⟨connectedComponentIn_subset _ _ hz, fun hzO => hyO ?_⟩
    rw [hO₁, connectedComponentIn_eq hzO, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy
  · rw [union_sdiff_self]
    exact union_eq_self_of_subset_left (connectedComponentIn_subset _ _)

/-- **Two rays that land at one point cut the parameters that do not escape at that point.**
A parameter other than the landing point that is approached from one of the two sectors lies in
the corresponding open piece. -/
theorem IsInverseMap.landing_cuts {e c : ℂ} (he : ‖e‖ = 1) {τ : ℝ} (h0 : 0 < τ)
    (h1 : τ < 2 * Real.pi)
    (hl₁ : Tendsto (fun r : ℝ => Ψ (r * e)) (𝓝[>] 1) (𝓝 c))
    (hl₂ : Tendsto (fun r : ℝ => Ψ (r * (e * Complex.exp (τ * Complex.I)))) (𝓝[>] 1) (𝓝 c)) :
    parameterEscape c = 0 ∧ ∃ O₁ O₂ : Set ℂ, IsOpen O₁ ∧ IsOpen O₂ ∧ Disjoint O₁ O₂ ∧
      {x | parameterEscape x = 0} \ {c} ⊆ O₁ ∪ O₂ ∧ c ∉ O₁ ∪ O₂ ∧
      (∀ x ∈ closure (sector Ψ e 0 τ), parameterEscape x = 0 → x ≠ c → x ∈ O₁) ∧
      (∀ x ∈ closure (sector Ψ e τ (2 * Real.pi)), parameterEscape x = 0 → x ≠ c → x ∈ O₂) := by
  obtain ⟨O₁, O₂, k1, k2, k3, k4, k5, k6⟩ := hΨ.rays_separate he h0 h1 hl₁ hl₂
  have hmem : ∀ x, parameterEscape x = 0 → x ≠ c → x ∈ O₁ ∪ O₂ := by
    intro x hx hxc
    rw [k4]
    rintro (h | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact hxc h
    · rw [hΨ.escape_ray he hr] at hx
      exact (Real.log_pos hr).ne' hx
    · rw [hΨ.escape_ray (norm_rotate he τ) hr] at hx
      exact (Real.log_pos hr).ne' hx
  refine ⟨hΨ.landing_mem he hl₁, O₁, O₂, k1, k2, k3, fun x hx => hmem x hx.1 hx.2, ?_, ?_, ?_⟩
  · rw [k4]; exact fun h => h (Or.inl rfl)
  · intro x hx h hc
    refine (hmem x h hc).resolve_right fun h' => ?_
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _ (k2.mem_nhds h')
    exact Set.disjoint_left.1 k3 (k5 hy2) hy1
  · intro x hx h hc
    refine (hmem x h hc).resolve_left fun h' => ?_
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _ (k1.mem_nhds h')
    exact Set.disjoint_left.1 k3 hy1 (k6 hy2)

end

/-! ### The archive's Mandelbrot set -/

theorem mem_mandelbrot_iff {c : ℂ} : c ∈ QuadraticTwinMLC.mandelbrot ↔ parameterEscape c = 0 := by
  rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape]; rfl

/-- The inverse of the exterior map exists, with no hypothesis. -/
theorem exists_inverse_of_exterior_map : ∃ Φ Ψ : ℂ → ℂ, IsInverseMap Ψ ∧
    BijOn Φ QuadraticTwinMLC.mandelbrotᶜ {w : ℂ | 1 < ‖w‖} ∧
    DifferentiableOn ℂ Φ QuadraticTwinMLC.mandelbrotᶜ ∧
    (∀ w : ℂ, 1 < ‖w‖ → Φ (Ψ w) = w) ∧ ∀ c ∈ QuadraticTwinMLC.mandelbrotᶜ, Ψ (Φ c) = c := by
  have hconn := mandelbrot_isConnected.isPreconnected
  rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape] at hconn
  have h : QuadraticTwinMLC.mandelbrotᶜ = {c : ℂ | 0 < parameterEscape c} := by
    ext c
    rw [mem_compl_iff, mem_mandelbrot_iff]
    exact (escape_nonneg c c).lt_iff_ne'.symm
  rw [h]
  exact exists_isInverseMap hconn

/-- The rays in the directions `e` and `e * exp (τ * I)` land at `p`, and `c` and `x` are
approached from the two different sectors between them. -/
def RayPairBetween (Ψ : ℂ → ℂ) (p c x : ℂ) : Prop :=
  ∃ (e : ℂ) (τ : ℝ), ‖e‖ = 1 ∧ 0 < τ ∧ τ < 2 * Real.pi ∧
    Tendsto (fun r : ℝ => Ψ (r * e)) (𝓝[>] 1) (𝓝 p) ∧
    Tendsto (fun r : ℝ => Ψ (r * (e * Complex.exp (τ * Complex.I)))) (𝓝[>] 1) (𝓝 p) ∧
    c ∈ closure (sector Ψ e 0 τ) ∧ x ∈ closure (sector Ψ e τ (2 * Real.pi))

/-- A pair of rays with a common landing point cuts the Mandelbrot set there. -/
theorem cutFrom_of_rayPair {Ψ : ℂ → ℂ} (hΨ : IsInverseMap Ψ) {p : ℂ}
    {c x : QuadraticTwinMLC.mandelbrot} (hc : (c : ℂ) ≠ p) (hx : (x : ℂ) ≠ p)
    (h : RayPairBetween Ψ p c x) :
    CutpointSeparation.CutFrom c x ∧ CutpointSeparation.CutFrom x c := by
  obtain ⟨e, τ, he, h0, h1, hl₁, hl₂, hcS, hxS⟩ := h
  obtain ⟨hp, O₁, O₂, k1, k2, k3, k4, k5, k6, k7⟩ := hΨ.landing_cuts he h0 h1 hl₁ hl₂
  have hpM : p ∈ QuadraticTwinMLC.mandelbrot := mem_mandelbrot_iff.2 hp
  set q : QuadraticTwinMLC.mandelbrot := ⟨p, hpM⟩ with hq
  have hcq : q ≠ c := fun h => hc (congrArg Subtype.val h).symm
  have hxq : q ≠ x := fun h => hx (congrArg Subtype.val h).symm
  have m1 : (c : ℂ) ∈ O₁ := k6 c hcS (mem_mandelbrot_iff.1 c.2) hc
  have m2 : (x : ℂ) ∈ O₂ := k7 x hxS (mem_mandelbrot_iff.1 x.2) hx
  have hU : IsOpen {y : QuadraticTwinMLC.mandelbrot | (y : ℂ) ∈ O₁} :=
    k1.preimage continuous_subtype_val
  have hV : IsOpen {y : QuadraticTwinMLC.mandelbrot | (y : ℂ) ∈ O₂} :=
    k2.preimage continuous_subtype_val
  have hd : Disjoint {y : QuadraticTwinMLC.mandelbrot | (y : ℂ) ∈ O₁}
      {y : QuadraticTwinMLC.mandelbrot | (y : ℂ) ∈ O₂} :=
    Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 k3 hy hy'
  have hcov : ({q}ᶜ : Set QuadraticTwinMLC.mandelbrot) =
      {y : QuadraticTwinMLC.mandelbrot | (y : ℂ) ∈ O₁} ∪
        {y : QuadraticTwinMLC.mandelbrot | (y : ℂ) ∈ O₂} := by
    ext y
    constructor
    · intro hy
      exact k4 ⟨mem_mandelbrot_iff.1 y.2, fun h => hy (Subtype.ext h)⟩
    · intro hy h
      have h' : y = q := h
      subst h'
      exact k5 hy
  exact ⟨⟨q, hcq, hxq, _, _, hU, hV, hd, hcov, m1, m2⟩,
    ⟨q, hxq, hcq, _, _, hV, hU, hd.symm, by rw [hcov, union_comm], m2, m1⟩⟩

/-- **Ray pairs give small connected neighborhoods.**  If every other parameter of the
Mandelbrot set is separated from `c` by a pair of rays with a common landing point, then `c` has
connected neighborhoods whose diameters tend to zero.  The landing and the separation are
hypotheses. -/
theorem shrinking_connected_nhds_of_rayPairs {Ψ : ℂ → ℂ} (hΨ : IsInverseMap Ψ)
    (c : QuadraticTwinMLC.mandelbrot)
    (h : ∀ x : QuadraticTwinMLC.mandelbrot, x ≠ c → ∃ p : ℂ, (c : ℂ) ≠ p ∧ (x : ℂ) ≠ p ∧
      (RayPairBetween Ψ p c x ∨ RayPairBetween Ψ p x c)) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  refine MandelbrotTip.shrinking_connected_nhds_of_separated c fun x hx => ?_
  obtain ⟨p, hc, hxp, h' | h'⟩ := h x hx
  · exact (cutFrom_of_rayPair hΨ hc hxp h').1
  · exact (cutFrom_of_rayPair hΨ hxp hc h').2

end MandelbrotRays
