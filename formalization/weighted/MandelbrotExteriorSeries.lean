import MandelbrotExterior
import QuadraticExteriorAnalytic

/-!
# The exterior series belongs to the exterior map

`QuadraticExteriorGauss.exterior` is a power series with rational coefficients, defined from the
critical orbit polynomials.  `QuadraticExteriorAnalytic` transfers it to any locally uniform limit
of the normalized jets of these polynomials, and takes the existence of that limit as a
hypothesis.  Here the hypothesis is proved.  The limit is the logarithmic derivative of the
exterior map of the Mandelbrot set in the coordinate `1 / c`.
-/

open Set Filter Topology QuadraticEscape

namespace MandelbrotExteriorSeries

open MandelbrotConnected MandelbrotExterior

/-- The normalization determines the exterior map. -/
theorem exterior_map_unique {Φ Ψ : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ Φ {c | 0 < parameterEscape c})
    (k1 : DifferentiableOn ℂ Ψ {c | 0 < parameterEscape c})
    (h2 : ∀ c, 0 < parameterEscape c → ‖Φ c‖ = Real.exp (parameterEscape c))
    (k2 : ∀ c, 0 < parameterEscape c → ‖Ψ c‖ = Real.exp (parameterEscape c))
    (h3 : Tendsto (fun c => Φ c / c) (Bornology.cobounded ℂ) (𝓝 1))
    (k3 : Tendsto (fun c => Ψ c / c) (Bornology.cobounded ℂ) (𝓝 1)) :
    ∀ c, 0 < parameterEscape c → Φ c = Ψ c := by
  have hΨ : ∀ c, 0 < parameterEscape c → Ψ c ≠ 0 := fun c hc => by
    rw [← norm_pos_iff, k2 c hc]; exact Real.exp_pos _
  set g : ℂ → ℂ := fun c => Φ c / Ψ c with hg
  have hgd : DifferentiableOn ℂ g {c | 0 < parameterEscape c} := h1.div k1 hΨ
  have hg1 : ∀ c, 0 < parameterEscape c → ‖g c‖ = 1 := fun c hc => by
    rw [hg, norm_div, h2 c hc, k2 c hc, div_self (Real.exp_pos _).ne']
  have hlim : Tendsto g (Bornology.cobounded ℂ) (𝓝 1) := by
    have h := h3.div k3 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_level 0] with c hc
    exact div_div_div_cancel_right₀ (ne_zero_of_escape hc) _ _
  intro c hc
  obtain ⟨T, hT, hcT, hTU, hTu⟩ := exists_unbounded le_rfl hc
  have hloc : ∀ᶠ y in 𝓝 c, g y = g c := by
    have hmem := isOpen_escaping.mem_nhds hc
    refine Complex.eventually_eq_of_isLocalMax_norm ?_ ?_
    · filter_upwards [hmem] with y hy using hgd.differentiableAt (isOpen_escaping.mem_nhds hy)
    · filter_upwards [hmem] with y hy
      change ‖g y‖ ≤ ‖g c‖
      rw [hg1 y hy, hg1 c hc]
  have han : AnalyticOnNhd ℂ g T := fun x hx => hgd.analyticAt (isOpen_escaping.mem_nhds (hTU x hx))
  have heq := han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => g c)
    analyticOnNhd_const hT hcT hloc
  have h4 : g c = 1 := by
    by_contra hne
    refine hTu ?_
    rw [Bornology.isBounded_def]
    filter_upwards [hlim.eventually_ne (Ne.symm hne)] with x hx hxT
    exact hx (heq hxT)
  exact (div_eq_one_iff_eq (hΨ c hc)).1 h4

/-- Let `P m t = t ^ 2 ^ m * orbit t⁻¹ m t⁻¹`, extended by `1` at `0`.  Near `0` the functions
`t * P m' / P m / 2 ^ m` converge locally uniformly to `t * H' / H` with `H t = t * Φ t⁻¹`,
extended by `1` at `0`. -/
theorem exists_jet_limit (hconn : IsPreconnected {c : ℂ | parameterEscape c = 0})
    {Φ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Φ {c | 0 < parameterEscape c})
    (h2 : ∀ c, 0 < parameterEscape c → ‖Φ c‖ = Real.exp (parameterEscape c))
    (h3 : Tendsto (fun c => Φ c / c) (Bornology.cobounded ℂ) (𝓝 1))
    {P : ℕ → ℂ → ℂ} (hP0 : ∀ m, P m 0 = 1)
    (hP : ∀ m t, t ≠ 0 → P m t = t ^ 2 ^ m * orbit t⁻¹ m t⁻¹) :
    ∃ r > 0,
      (∀ m, DifferentiableOn ℂ (fun t => t * deriv (P m) t / P m t / 2 ^ m) (Metric.ball 0 r)) ∧
      TendstoLocallyUniformlyOn (fun m t => t * deriv (P m) t / P m t / 2 ^ m)
        (fun t => t * deriv (Function.update (fun t => t * Φ t⁻¹) 0 1) t /
          Function.update (fun t => t * Φ t⁻¹) 0 1 t) atTop (Metric.ball 0 r) := by
  classical
  obtain ⟨E, A, hE1, hE2, hE3, hA1, hA2, hA3, N, hN⟩ := exists_limit_log hconn
  have hexpA : Tendsto (fun c => Complex.exp (A c)) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hA3
  have hΦ : ∀ c, 0 < parameterEscape c → Φ c = c * Complex.exp (A c) := by
    refine exterior_map_unique h1 (differentiableOn_id.mul hA1.cexp) h2 hA2 h3 (hexpA.congr' ?_)
    filter_upwards [eventually_level 0] with c hc
    exact (mul_div_cancel_left₀ _ (ne_zero_of_escape hc)).symm
  have hinv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), 1 < parameterEscape u⁻¹ ∧ 3 ≤ ‖u⁻¹‖ :=
    hinv.eventually ((eventually_level 1).and
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop 3))
  obtain ⟨r', hr'0, hr'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r := min r' 1 with hr
  have hr0 : 0 < r := lt_min hr'0 one_pos
  have hB : ∀ t ∈ Metric.ball (0 : ℂ) r, t ≠ 0 → 1 < parameterEscape t⁻¹ ∧ 3 ≤ ‖t⁻¹‖ :=
    fun t ht h0 => hr' ⟨Metric.ball_subset_ball (min_le_left _ _) ht, h0⟩
  -- a function near infinity, moved to the origin
  have hmove : ∀ L : ℂ → ℂ, DifferentiableOn ℂ L {c | 0 < parameterEscape c} →
      Tendsto L (Bornology.cobounded ℂ) (𝓝 0) →
      DifferentiableOn ℂ (Function.update (fun t => L t⁻¹) 0 0) (Metric.ball 0 r) := by
    intro L hL hL0
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 hr0)).1 ⟨?_, ?_⟩
    · intro t ht
      have ht0 : t ≠ 0 := ht.2
      have h : DifferentiableAt ℂ (fun t => L t⁻¹) t :=
        (hL.differentiableAt (isOpen_escaping.mem_nhds
          (one_pos.trans (hB t ht.1 ht0).1))).comp t (differentiableAt_inv ht0)
      refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds ht0] with u hu using Function.update_of_ne hu _ _
    · exact continuousAt_update_same.2 (hL0.comp hinv)
  set α : ℕ → ℂ → ℂ := fun m => Function.update (fun t => E m t⁻¹) 0 0 with hα
  set β : ℂ → ℂ := Function.update (fun t => A t⁻¹) 0 0 with hβ
  have hαd : ∀ m, DifferentiableOn ℂ (α m) (Metric.ball 0 r) := fun m => hmove _ (hE1 m) (hE3 m)
  have hβd : DifferentiableOn ℂ β (Metric.ball 0 r) := hmove _ hA1 hA3
  have hαP : ∀ m, ∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (α m t) = P m t := by
    intro m t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hα, hP0]
    · simp only [hα, Function.update_of_ne ht0]
      rw [hE2 m _ (one_pos.trans (hB t ht ht0).1), hP m t ht0, inv_pow, div_inv_eq_mul, mul_comm]
  have hβH : ∀ t ∈ Metric.ball (0 : ℂ) r,
      Complex.exp (β t) = Function.update (fun t => t * Φ t⁻¹) 0 1 t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hβ]
    · simp only [hβ, Function.update_of_ne ht0]
      rw [hΦ _ (one_pos.trans (hB t ht ht0).1), mul_inv_cancel_left₀ ht0]
  -- logarithmic derivatives
  have hlog : ∀ (l q : ℂ → ℂ), DifferentiableOn ℂ l (Metric.ball 0 r) →
      (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (l t) = q t) →
      ∀ t ∈ Metric.ball (0 : ℂ) r, t * deriv q t / q t = t * deriv l t := by
    intro l q hl hq t ht
    have hmem := Metric.isOpen_ball.mem_nhds ht
    have h : q =ᶠ[𝓝 t] fun t => Complex.exp (l t) := by
      filter_upwards [hmem] with u hu using (hq u hu).symm
    rw [h.deriv_eq, (hl.differentiableAt hmem).hasDerivAt.cexp.deriv, ← hq t ht]
    field_simp [Complex.exp_ne_zero (l t)]
  have hjet : ∀ m, ∀ t ∈ Metric.ball (0 : ℂ) r,
      t * deriv (fun u => α m u / 2 ^ m) t = t * deriv (P m) t / P m t / 2 ^ m := by
    intro m t ht
    rw [hlog (α m) (P m) (hαd m) (hαP m) t ht, deriv_div_const, mul_div_assoc]
  have hunif : TendstoLocallyUniformlyOn (fun m t => α m t / 2 ^ m) β atTop (Metric.ball 0 r) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun m : ℕ => 1 / 2 / (2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop (N + M)] with n hn t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa [hα, hβ] using hε
    · simp only [hα, hβ, Function.update_of_ne ht0]
      rw [dist_comm, dist_eq_norm]
      exact (hN _ (hB t ht ht0).2 (hB t ht ht0).1 m).trans_lt (hM m (by omega))
  have hαd' : ∀ m, DifferentiableOn ℂ (fun t => α m t / 2 ^ m) (Metric.ball 0 r) :=
    fun m => (hαd m).div_const _
  have hder := hunif.deriv (Eventually.of_forall hαd') Metric.isOpen_ball
  refine ⟨r, hr0, fun m => ?_, ?_⟩
  · exact (differentiableOn_id.mul ((hαd' m).deriv Metric.isOpen_ball)).congr
      fun t ht => (hjet m t ht).symm
  · rw [Metric.tendstoLocallyUniformlyOn_iff] at hder ⊢
    intro ε hε x hx
    obtain ⟨t, ht, h⟩ := hder ε hε x hx
    refine ⟨t ∩ Metric.ball 0 r, inter_mem ht self_mem_nhdsWithin, h.mono fun n hn y hy => ?_⟩
    have h4 := hn y hy.1
    have hy1 : ‖y‖ ≤ 1 :=
      ((mem_ball_zero_iff.1 hy.2).trans_le (min_le_right _ _)).le
    rw [hlog β _ hβd hβH y hy.2, ← hjet n y hy.2, dist_eq_norm, ← mul_sub, norm_mul]
    rw [dist_eq_norm] at h4
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hy1) h4

open QuadraticExteriorAnalytic

/-- The two recursions for the critical orbit used in the archive agree. -/
theorem orbit_critical (c : ℂ) (m : ℕ) :
    LoopsQuadraticTransversality.orbit c (m + 1) = orbit c m c := by
  induction m with
  | zero => simp [LoopsQuadraticTransversality.orbit, orbit]
  | succ m ih =>
    rw [LoopsQuadraticTransversality.orbit, ih]
    rfl

/-- The properties that `MandelbrotExterior.mandelbrot_exterior_uniformization` provides and
that determine the exterior map. -/
structure IsExteriorMap (Φ : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ Φ QuadraticTwinMLC.mandelbrotᶜ
  log_norm : ∀ c ∈ QuadraticTwinMLC.mandelbrotᶜ, Real.log ‖Φ c‖ = parameterEscape c
  one_lt_norm : ∀ c ∈ QuadraticTwinMLC.mandelbrotᶜ, 1 < ‖Φ c‖
  tendsto_div : Tendsto (fun c => Φ c / c) (Bornology.cobounded ℂ) (𝓝 1)

theorem IsExteriorMap.norm_eq {Φ : ℂ → ℂ} (h : IsExteriorMap Φ) (c : ℂ)
    (hc : 0 < parameterEscape c) : ‖Φ c‖ = Real.exp (parameterEscape c) := by
  have hc' : c ∈ QuadraticTwinMLC.mandelbrotᶜ := by rw [compl_mandelbrot]; exact hc
  rw [← h.log_norm c hc', Real.exp_log (one_pos.trans (h.one_lt_norm c hc'))]

/-- `t ↦ t * Φ (1 / t)`, with the value `1` at `t = 0`. -/
noncomputable def reciprocal (Φ : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun t => t * Φ t⁻¹) 0 1

/-- The logarithmic derivative of the exterior map in the coordinate `t = 1 / c`. -/
noncomputable def logDerivative (Φ : ℂ → ℂ) (t : ℂ) : ℂ :=
  t * deriv (reciprocal Φ) t / reciprocal Φ t

/-- The archive's normalized jets converge to the logarithmic derivative of the exterior map. -/
theorem normalizedJet_tendsto {Φ : ℂ → ℂ} (h : IsExteriorMap Φ) : ∃ r > 0,
    (∀ m, DifferentiableOn ℂ (normalizedJet m) (Metric.ball 0 r)) ∧
      TendstoLocallyUniformlyOn normalizedJet (logDerivative Φ) atTop (Metric.ball 0 r) := by
  have hconn := mandelbrot_isConnected.isPreconnected
  rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape] at hconn
  have hd := h.differentiableOn
  rw [compl_mandelbrot] at hd
  exact exists_jet_limit hconn hd h.norm_eq h.tendsto_div (P := reverseFun) reverseFun_zero
    fun m t ht => by rw [reverseFun_actual m t ht, orbit_critical]

theorem exists_isExteriorMap : ∃ Φ : ℂ → ℂ, IsExteriorMap Φ ∧
    BijOn Φ QuadraticTwinMLC.mandelbrotᶜ {w : ℂ | 1 < ‖w‖} := by
  obtain ⟨Φ, h1, h2, -, h4, h5⟩ := mandelbrot_exterior_uniformization
  exact ⟨Φ, ⟨h1, h4, fun c hc => h2.mapsTo hc, h5⟩, h2⟩

theorem IsExteriorMap.eqOn {Φ Ψ : ℂ → ℂ} (h : IsExteriorMap Φ) (k : IsExteriorMap Ψ) :
    EqOn Φ Ψ QuadraticTwinMLC.mandelbrotᶜ := by
  have hd := h.differentiableOn
  have kd := k.differentiableOn
  rw [compl_mandelbrot] at hd kd ⊢
  exact fun c hc => exterior_map_unique hd kd h.norm_eq k.norm_eq h.tendsto_div k.tendsto_div c hc

/-- **The archive's exterior series is the Taylor series of the exterior map's logarithmic
derivative.** -/
theorem taylor_logDerivative {Φ : ℂ → ℂ} (h : IsExteriorMap Φ) :
    Taylor (logDerivative Φ) = QuadraticExteriorComplex.complexExterior := by
  obtain ⟨r, hr, h1, h2⟩ := normalizedJet_tendsto h
  exact Taylor_limit Metric.isOpen_ball (Metric.mem_ball_self hr) h1 h2

/-- The logarithmic derivative of the exterior map is not algebraic over `ℂ(t)`. -/
theorem logDerivative_no_relation {Φ : ℂ → ℂ} (h : IsExteriorMap Φ)
    (b : ℕ → Polynomial ℂ) (N : ℕ) (hb : b (N + 1) ≠ 0) :
    ¬ ((fun z => ∑ j ∈ Finset.range (N + 2), (b j).eval z * logDerivative Φ z ^ j) =ᶠ[𝓝 0]
      fun _ => (0 : ℂ)) := by
  obtain ⟨r, hr, h1, h2⟩ := normalizedJet_tendsto h
  exact analytic_no_relation_of_limit Metric.isOpen_ball (Metric.mem_ball_self hr) h1 h2 b N hb

end MandelbrotExteriorSeries
