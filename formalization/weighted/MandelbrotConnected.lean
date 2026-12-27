import QuadraticTwinMLC

/-!
# The archive's Mandelbrot set is connected

`QuadraticTwinMLC.mandelbrot`, the set of parameters with a bounded critical orbit, is connected.
Every theorem here is about the actual maps `z ↦ z ^ 2 + c`; nothing is assumed.

The proof counts zeros of the iterates of the critical value and does not construct the
uniformization of the complement.

1. If the critical point has not escaped below a level, the sublevel set of an iterate is connected
   (`isPreconnected_sublevel`). All zeros of all iterates lie in such sets.
2. So `orbit c n z / z ^ 2 ^ n` has a continuous logarithm where the escape rate exceeds that of
   the critical point (`exists_normalized_log`).
3. Its value at the critical value `z = c` is continuous in `c`: along a loop of escaping
   parameters, the `n`-th iterate of `c` winds `2 ^ n` times as often as `c`
   (`exists_parameter_log`).
4. If the set split into two closed pieces, the piece without `0` would therefore contain no zero
   of any iterate (`orbit_ne_zero_of_split`), against the maximum principle for the reciprocal.
-/

open Set Filter Topology QuadraticEscape

namespace MandelbrotConnected

/-- For a fixed parameter the escape rate is continuous in the starting point. -/
theorem continuous_escape_right (c : ℂ) : Continuous fun w => escape c w := by
  simpa only [Function.comp_def] using escape_continuous.comp (Continuous.prodMk_right c)

/-- If `K` is connected and contains the critical value `c`, then its preimage under
`z ↦ z ^ 2 + c` is connected. -/
theorem isPreconnected_preimage_quadratic {c : ℂ} {K : Set ℂ} (hK : IsPreconnected K)
    (hc : c ∈ K) : IsPreconnected {z : ℂ | z ^ 2 + c ∈ K} := by
  have hopen : ∀ O : Set ℂ, IsOpen O → IsOpen ((fun z : ℂ => z ^ 2 + c) '' O) := by
    intro O hO
    have han : AnalyticOnNhd ℂ (fun z : ℂ => z ^ 2 + c) univ := fun z _ => by fun_prop
    rcases han.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
    · exfalso
      have h0 := hw 0 trivial
      have h1 := hw 1 trivial
      norm_num at h0 h1
      rw [← h0] at h1
      norm_num at h1
    · exact h O (subset_univ _) hO
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → (∀ z, z ∈ u → -z ∈ u) → (∀ z, z ∈ v → -z ∈ v) →
      {z : ℂ | z ^ 2 + c ∈ K} ⊆ u ∪ v → ({z : ℂ | z ^ 2 + c ∈ K} ∩ u).Nonempty →
      ({z : ℂ | z ^ 2 + c ∈ K} ∩ v).Nonempty → ({z : ℂ | z ^ 2 + c ∈ K} ∩ (u ∩ v)).Nonempty := by
    rintro u v hu hv hsu hsv hcov ⟨x, hxK, hxu⟩ ⟨y, hyK, hyv⟩
    have hcov' : K ⊆ (fun z : ℂ => z ^ 2 + c) '' u ∪ (fun z : ℂ => z ^ 2 + c) '' v := by
      intro k hk
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (k - c) two_pos
      have hzk : z ^ 2 + c = k := by rw [hz]; ring
      have : z ∈ {z : ℂ | z ^ 2 + c ∈ K} := by simpa [hzk] using hk
      rcases hcov this with h | h
      · exact Or.inl ⟨z, h, hzk⟩
      · exact Or.inr ⟨z, h, hzk⟩
    obtain ⟨k, hkK, ⟨a, hau, ha⟩, ⟨b, hbv, hb⟩⟩ := hK _ _ (hopen u hu) (hopen v hv) hcov'
      ⟨_, hxK, x, hxu, rfl⟩ ⟨_, hyK, y, hyv, rfl⟩
    have hab : a ^ 2 = b ^ 2 := by
      have : a ^ 2 + c = b ^ 2 + c := ha.trans hb.symm
      exact add_right_cancel this
    refine ⟨a, ?_, hau, ?_⟩
    · change a ^ 2 + c ∈ K
      rw [show a ^ 2 + c = k from ha]; exact hkK
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab with h | h
      · rwa [h]
      · rw [h]; exact hsv b hbv
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  -- it is enough to treat the case where the critical point lies in the first set
  have main : ∀ u v : Set ℂ, IsOpen u → IsOpen v → {z : ℂ | z ^ 2 + c ∈ K} ⊆ u ∪ v →
      {z : ℂ | z ^ 2 + c ∈ K} ∩ (u ∩ v) = ∅ → (0 : ℂ) ∈ u → {z : ℂ | z ^ 2 + c ∈ K} ⊆ u := by
    intro u v hu hv hcov hdisj h0
    by_contra hnot
    obtain ⟨y, hyK, hyu⟩ := not_subset.1 hnot
    have hneg : ∀ z : ℂ, z ∈ {z : ℂ | z ^ 2 + c ∈ K} → -z ∈ {z : ℂ | z ^ 2 + c ∈ K} := by
      intro z hz; simpa using hz
    have hyv : y ∈ v := (hcov hyK).resolve_left hyu
    obtain ⟨w, hwK, ⟨hw1, hw2⟩, hw3⟩ := key (u ∩ Neg.neg ⁻¹' u) (v ∪ Neg.neg ⁻¹' v)
      (hu.inter (hu.preimage continuous_neg)) (hv.union (hv.preimage continuous_neg))
      (fun z hz => ⟨hz.2, by simpa using hz.1⟩)
      (fun z hz => hz.elim (fun h => Or.inr (by simpa using h)) (fun h => Or.inl h))
      (by
        intro z hz
        rcases hcov hz with h | h
        · rcases hcov (hneg z hz) with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl h))
      ⟨0, by simpa using hc, h0, by simpa using h0⟩ ⟨y, hyK, Or.inl hyv⟩
    rcases hw3 with h | h
    · exact (Set.eq_empty_iff_forall_notMem.1 hdisj w) ⟨hwK, hw1, h⟩
    · exact (Set.eq_empty_iff_forall_notMem.1 hdisj (-w)) ⟨hneg w hwK, hw2, h⟩
  have h0 : (0 : ℂ) ∈ {z : ℂ | z ^ 2 + c ∈ K} := by simpa using hc
  rcases hcov h0 with h | h
  · exact Or.inl (main u v hu hv hcov hdisj h)
  · exact Or.inr (main v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

theorem lt_norm_step {c w : ℂ} {R : ℝ} (hR : 2 ≤ R) (hc : ‖c‖ ≤ R) (hw : R < ‖w‖) :
    R < ‖w ^ 2 + c‖ := by
  have h1 : ‖w ^ 2‖ ≤ ‖w ^ 2 + c‖ + ‖c‖ := by
    have h := norm_sub_le (w ^ 2 + c) c
    rwa [add_sub_cancel_right] at h
  rw [norm_pow] at h1
  nlinarith

/-- A sublevel set of an iterate is connected as long as the critical orbit stays inside. -/
theorem isPreconnected_sublevel {c : ℂ} {R : ℝ} (hR : 2 ≤ R) (hc : ‖c‖ ≤ R) (N : ℕ)
    (h0 : ‖orbit c N 0‖ ≤ R) : IsPreconnected {z : ℂ | ‖orbit c N z‖ ≤ R} := by
  induction N with
  | zero =>
    have : {z : ℂ | ‖orbit c 0 z‖ ≤ R} = Metric.closedBall 0 R := by
      ext z; simp [orbit]
    rw [this]
    exact (convex_closedBall (0 : ℂ) R).isPreconnected
  | succ N ih =>
    have hN : ‖orbit c N 0‖ ≤ R := by
      by_contra h
      exact absurd h0 (not_le.2 (lt_norm_step hR hc (not_le.1 h)))
    have hset : {z : ℂ | ‖orbit c (N + 1) z‖ ≤ R} = {z : ℂ | z ^ 2 + c ∈ {w | ‖orbit c N w‖ ≤ R}} := by
      ext z; simp only [mem_setOf_eq, orbit_shift]
    rw [hset]
    refine isPreconnected_preimage_quadratic (ih hN) ?_
    change ‖orbit c N c‖ ≤ R
    have := orbit_shift c 0 N
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at this
    rw [this]; exact h0

/-- The escape rate at a point dominates the one at the critical value, far from the origin. -/
theorem parameterEscape_le_escape {c z : ℂ} (hc : ‖c‖ ≤ 4) (hz : 6 ≤ ‖z‖) :
    parameterEscape c ≤ escape c z := by
  have key : ∀ n, ‖orbit c n c‖ + 2 ≤ ‖orbit c n z‖ ∧ 6 ≤ ‖orbit c n z‖ := by
    intro n
    induction n with
    | zero => exact ⟨by simp only [orbit]; linarith, hz⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : ‖orbit c (n + 1) c‖ ≤ ‖orbit c n c‖ ^ 2 + ‖c‖ := by
        have h := norm_add_le (orbit c n c ^ 2) c
        rwa [norm_pow] at h
      have h4 : ‖orbit c n z‖ ^ 2 ≤ ‖orbit c (n + 1) z‖ + ‖c‖ := by
        have h := norm_sub_le (orbit c n z ^ 2 + c) c
        rwa [add_sub_cancel_right, norm_pow] at h
      have h5 := norm_nonneg (orbit c n c)
      constructor <;> nlinarith
  refine le_of_tendsto_of_tendsto' (escape_tendsto c c) (escape_tendsto c z) fun n => ?_
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos n).le
  refine Real.log_le_log (size_pos _) (max_le_max le_rfl ?_)
  linarith [(key n).1]

theorem escape_of_orbit_eq_zero {c z : ℂ} {n : ℕ} (h : orbit c n z = 0) :
    escape c z ≤ escape c 0 := by
  have h1 := escape_iterate c z n
  rw [h] at h1
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith [escape_nonneg c z]

/-- Between two levels of the escape rate lies a sublevel set of an iterate. -/
theorem exists_iterate_level {c : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (N : ℕ) (R : ℝ), 2 ≤ R ∧ ‖c‖ ≤ R ∧ (∀ z, escape c z ≤ a → ‖orbit c N z‖ ≤ R) ∧
      ∀ z, ‖orbit c N z‖ ≤ R → escape c z ≤ b := by
  set m := (a + b) / 2 with hm
  have hm0 : 0 < m := by simp only [hm]; linarith
  obtain ⟨N₁, hN₁⟩ := escape_uniform ‖c‖ ((b - a) / 2) (by linarith)
  have hlim : Tendsto (fun N : ℕ => Real.exp (2 ^ N * m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hm0)
  obtain ⟨N, hN, hN'⟩ := ((hlim.eventually_ge_atTop (max 2 ‖c‖)).and
    (eventually_ge_atTop N₁)).exists
  have hw : weight N * 2 ^ N = 1 := by
    rw [weight, ← mul_pow]; norm_num
  have hwp := weight_pos N
  refine ⟨N, Real.exp (2 ^ N * m), (le_max_left _ _).trans hN, (le_max_right _ _).trans hN, ?_, ?_⟩
  · intro z hz
    have h1 := (abs_lt.1 (hN₁ N hN' c z le_rfl)).2
    have h2 : weight N * logSize (orbit c N z) < m := by
      have : approx c z N = weight N * logSize (orbit c N z) := rfl
      rw [← this]; simp only [hm]; linarith
    have h3 : logSize (orbit c N z) < 2 ^ N * m := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hwp.le
      rw [← mul_assoc, hw, one_mul] at this
      linarith
    refine (norm_le_size _).trans ?_
    rw [← Real.log_le_iff_le_exp (size_pos _)]
    exact h3.le
  · intro z hz
    have h1 := (abs_lt.1 (hN₁ N hN' c z le_rfl)).1
    have h2 : logSize (orbit c N z) ≤ 2 ^ N * m := by
      refine (Real.log_le_iff_le_exp (size_pos _)).2 (max_le ?_ hz)
      exact Real.one_le_exp (by positivity)
    have h3 : approx c z N ≤ m := by
      have := mul_le_mul_of_nonneg_left h2 hwp.le
      rw [← mul_assoc, hw, one_mul] at this
      exact this
    simp only [hm] at h3; linarith

/-- Every point outside a sublevel set of the escape rate is joined to the far region
by a path on which the escape rate stays large. -/
theorem exists_escape_path {c z : ℂ} {s : ℝ} (hs : 0 ≤ s) (hz : s < escape c z) (ρ : ℝ) :
    ∃ T : Set ℂ, IsCompact T ∧ IsPreconnected T ∧ z ∈ T ∧ (∀ w ∈ T, s < escape c w) ∧
      ∃ w ∈ T, ρ ≤ ‖w‖ := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hz
  obtain ⟨N, R, hR, -, h1, h2⟩ := exists_iterate_level (c := c) hs hb1
  have hcont : Continuous fun w => orbit c N w :=
    (orbit_continuous N).comp (Continuous.prodMk_right c)
  have hdiff : Differentiable ℂ fun w => orbit c N w := by
    clear h1 h2 hcont
    induction N with
    | zero => exact differentiable_id
    | succ N ih => exact (ih.pow 2).add_const c
  set Ω : Set ℂ := {w | R < ‖orbit c N w‖} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const hcont.norm
  have hzΩ : z ∈ Ω := by
    by_contra h
    exact absurd (h2 z (not_lt.1 h)) (not_le.2 hb2)
  set V := connectedComponentIn Ω z with hV
  have hVo : IsOpen V := hΩo.connectedComponentIn
  have hzV : z ∈ V := mem_connectedComponentIn hzΩ
  have hVΩ : V ⊆ Ω := connectedComponentIn_subset _ _
  have hVc : IsConnected V := ⟨⟨z, hzV⟩, isPreconnected_connectedComponentIn⟩
  have hunb : ∃ w ∈ V, ρ ≤ ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have hbdd : Bornology.IsBounded V :=
      isBounded_iff_forall_norm_le.2 ⟨ρ, fun w hw => (hcon w hw).le⟩
    have hfr : ∀ w ∈ frontier V, ‖orbit c N w‖ ≤ R := by
      intro w hw
      by_contra h
      have hwΩ : w ∈ Ω := not_le.1 h
      rw [hVo.frontier_eq] at hw
      have hmem : connectedComponentIn Ω w ∈ 𝓝 w :=
        hΩo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hwΩ)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hw.1 _ hmem
      have e1 := connectedComponentIn_eq hy1
      have e2 := connectedComponentIn_eq hy2
      exact hw.2 (by rw [hV, e2, ← e1]; exact mem_connectedComponentIn hwΩ)
    have := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hdiff.diffContOnCl hfr
      (subset_closure hzV)
    exact absurd this (not_le.2 hzΩ)
  obtain ⟨w, hwV, hw⟩ := hunb
  obtain ⟨γ, hγ⟩ := (hVo.isConnected_iff_isPathConnected.1 hVc).joinedIn z hzV w hwV
  refine ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
    ⟨0, γ.source⟩, ?_, w, ⟨1, γ.target⟩, hw⟩
  rintro _ ⟨t, rfl⟩
  by_contra h
  exact absurd (h1 _ (not_lt.1 h)) (not_le.2 (hVΩ (hγ t)))
/-! ### Continuous logarithms -/

theorem eq_zero_of_exp_eq_one {a : ℂ} (h : Complex.exp a = 1) (ha : ‖a‖ < 2 * Real.pi) : a = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 h
  have hn : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn] at ha
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hcon
    nlinarith [Real.pi_pos, not_lt.1 hcon]
  have h2 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  simp [h2]

/-- Two continuous logarithms of the same function differ by a constant on a connected set. -/
theorem eq_of_exp_eq_one {X : Type*} [TopologicalSpace X] {T : Set X} (hT : IsPreconnected T)
    {g : X → ℂ} (hg : ContinuousOn g T) (h : ∀ x ∈ T, Complex.exp (g x) = 1) {x y : X}
    (hx : x ∈ T) (hy : y ∈ T) : g x = g y := by
  refine hT.induction₂ (fun x y => g x = g y) (fun x hx => ?_) (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) hx hy
  have h1 : ∀ᶠ y in 𝓝[T] x, dist (g y) (g x) < 2 * Real.pi :=
    (hg x hx) (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hyT
  have : g x - g y = 0 := by
    refine eq_zero_of_exp_eq_one ?_ ?_
    · rw [Complex.exp_sub, h x hx, h y hyT, div_one]
    · rwa [← dist_eq_norm, dist_comm]
  exact sub_eq_zero.1 this

/-- `F` has a continuous logarithm on `Ω` that vanishes at infinity. -/
def HasLog (Ω : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ l : ℂ → ℂ, ContinuousOn l Ω ∧ (∀ z ∈ Ω, Complex.exp (l z) = F z) ∧
    Tendsto l (Bornology.cobounded ℂ ⊓ 𝓟 Ω) (𝓝 0)

theorem HasLog.mul {Ω : Set ℂ} {F G H : ℂ → ℂ} (hF : HasLog Ω F) (hG : HasLog Ω G)
    (h : ∀ z ∈ Ω, H z = F z * G z) : HasLog Ω H := by
  obtain ⟨l, h1, h2, h3⟩ := hF
  obtain ⟨m, k1, k2, k3⟩ := hG
  refine ⟨fun z => l z + m z, h1.add k1, fun z hz => ?_, by simpa using h3.add k3⟩
  rw [Complex.exp_add, h2 z hz, k2 z hz, h z hz]

theorem hasLog_ratio {Ω : Set ℂ} {a b : ℂ} {d : ℝ} (hd : ∀ z ∈ Ω, d ≤ ‖z - a‖)
    (hab : ‖b - a‖ < d) : HasLog Ω fun z => (z - b) / (z - a) := by
  have hd0 : 0 < d := (norm_nonneg _).trans_lt hab
  have hne : ∀ z ∈ Ω, z - a ≠ 0 := fun z hz => norm_pos_iff.1 (hd0.trans_le (hd z hz))
  have hsmall : ∀ z ∈ Ω, ‖(b - a) / (z - a)‖ < 1 := fun z hz => by
    rw [norm_div, div_lt_one (hd0.trans_le (hd z hz))]
    exact hab.trans_le (hd z hz)
  have hslit : ∀ z ∈ Ω, 1 - (b - a) / (z - a) ∈ Complex.slitPlane := fun z hz => by
    refine Or.inl ?_
    have := (Complex.abs_re_le_norm ((b - a) / (z - a))).trans_lt (hsmall z hz)
    have := (abs_lt.1 this).2
    simp only [Complex.sub_re, Complex.one_re]; linarith
  refine ⟨fun z => Complex.log (1 - (b - a) / (z - a)), ?_, ?_, ?_⟩
  · refine ContinuousOn.clog ?_ hslit
    exact continuousOn_const.sub (continuousOn_const.div (by fun_prop) hne)
  · intro z hz
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
    field_simp [hne z hz]
    ring
  · have h1 : Tendsto (fun z : ℂ => (b - a) / (z - a)) (Bornology.cobounded ℂ) (𝓝 0) := by
      have h2 : Tendsto (fun z : ℂ => z - a) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
        simpa [sub_eq_add_neg] using tendsto_add_const_cobounded (-a)
      simpa [div_eq_mul_inv] using (tendsto_inv₀_cobounded.comp h2).const_mul (b - a)
    have h3 : Tendsto (fun z : ℂ => 1 - (b - a) / (z - a)) (Bornology.cobounded ℂ) (𝓝 1) := by
      simpa using h1.const_sub 1
    have h4 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h3
    rw [Complex.log_one] at h4
    exact h4.mono_left inf_le_left

/-- Moving a root inside a connected set that stays away from `Ω`. -/
theorem hasLog_factor {Ω D : Set ℂ} (hD : IsPreconnected D) (h0 : (0 : ℂ) ∈ D) {d : ℝ}
    (hd0 : 0 < d) (hd : ∀ a ∈ D, ∀ z ∈ Ω, d ≤ ‖z - a‖) {a : ℂ} (ha : a ∈ D) :
    HasLog Ω fun z => (z - a) / z := by
  have h := hD.induction₂ (fun a b => HasLog Ω fun z => (z - b) / (z - a)) (fun a ha => ?_)
    (fun a b e ha hb he h1 h2 => ?_) (fun a b ha hb h1 => ?_) h0 ha
  · simpa using h
  · have : ∀ᶠ b in 𝓝[D] a, dist b a < d := nhdsWithin_le_nhds (Metric.ball_mem_nhds a hd0)
    filter_upwards [this] with b hb
    exact hasLog_ratio (hd a ha) (by rwa [← dist_eq_norm])
  · refine h1.mul h2 fun z hz => ?_
    have : z - b ≠ 0 := norm_pos_iff.1 (hd0.trans_le (hd b hb z hz))
    field_simp
  · obtain ⟨l, k1, k2, k3⟩ := h1
    refine ⟨fun z => -l z, k1.neg, fun z hz => ?_, by simpa using k3.neg⟩
    rw [Complex.exp_neg, k2 z hz, inv_div]

theorem hasLog_multiset {Ω D : Set ℂ} (hD : IsPreconnected D) (h0 : (0 : ℂ) ∈ D) {d : ℝ}
    (hd0 : 0 < d) (hd : ∀ a ∈ D, ∀ z ∈ Ω, d ≤ ‖z - a‖) (m : Multiset ℂ) (hm : ∀ a ∈ m, a ∈ D) :
    HasLog Ω fun z => (m.map fun a => z - a).prod / z ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, continuousOn_const, fun z _ => by simp, tendsto_const_nhds⟩
  | cons a m ih =>
    refine (hasLog_factor hD h0 hd0 hd (hm a (Multiset.mem_cons_self a m))).mul
      (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)) fun z _ => ?_
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    rw [div_mul_div_comm]

/-- The iterates split into linear factors. -/
theorem exists_roots (c : ℂ) (n : ℕ) : ∃ m : Multiset ℂ, Multiset.card m = 2 ^ n ∧
    ∀ z, orbit c n z = (m.map fun a => z - a).prod := by
  induction n with
  | zero => exact ⟨{0}, by simp, fun z => by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨m, h1, h2⟩ := ih
    have hs : ∀ a : ℂ, ∃ b : ℂ, b ^ 2 = a - c := fun a =>
      IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    choose r hr using hs
    refine ⟨m.map r + m.map fun a => -r a, by simp [h1, pow_succ, mul_two], fun z => ?_⟩
    rw [← orbit_shift, h2, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
      Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp]
    linear_combination (hr a)

/-- Away from the origin the iterates look like their leading term, uniformly in `c`. -/
theorem exists_far (n : ℕ) : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ ρ : ℝ, 6 ≤ ρ ∧ ∀ c z : ℂ, ‖c‖ ≤ 4 →
    ρ ≤ ‖z‖ → ‖orbit c n z / z ^ 2 ^ n - 1‖ < ε := by
  induction n with
  | zero =>
    intro ε hε _
    refine ⟨6, le_rfl, fun c z _ hz => ?_⟩
    have : z ≠ 0 := norm_pos_iff.1 (by linarith)
    simp [orbit, div_self this, hε]
  | succ n ih =>
    intro ε hε hε1
    obtain ⟨ρ, h6, hρ⟩ := ih (ε / 6) (by positivity) (by linarith)
    refine ⟨max ρ (12 / ε), h6.trans (le_max_left _ _), fun c z hc hz => ?_⟩
    have hz1 := (le_max_left _ _).trans hz
    have hz2 := (le_max_right _ _).trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h := hρ c z hc hz1
    set w := orbit c n z / z ^ 2 ^ n with hw
    have heq : orbit c (n + 1) z / z ^ 2 ^ (n + 1) - 1 =
        (w - 1) * ((w - 1) + 2) + c / z ^ 2 ^ (n + 1) := by
      have hp : z ^ 2 ^ (n + 1) = (z ^ 2 ^ n) ^ 2 := by rw [← pow_mul, pow_succ]
      have hp0 : z ^ 2 ^ n ≠ 0 := pow_ne_zero _ hz0
      rw [hw, hp, orbit]
      field_simp
      ring
    have h1 : ‖c / z ^ 2 ^ (n + 1)‖ ≤ ε / 3 := by
      rw [norm_div, norm_pow]
      have h2 : ‖z‖ ≤ ‖z‖ ^ 2 ^ (n + 1) :=
        le_self_pow₀ (by linarith) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have h3 : 12 ≤ ‖z‖ * ε := (div_le_iff₀ hε).1 hz2
      nlinarith
    have h4 : ‖(w - 1) + 2‖ ≤ ε / 6 + 2 := by
      refine (norm_add_le _ _).trans ?_
      have : ‖(2 : ℂ)‖ = 2 := by simp
      linarith
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul]
    nlinarith [norm_nonneg (w - 1), norm_nonneg ((w - 1) + 2)]
theorem tendsto_ratio {c : ℂ} (hc : ‖c‖ ≤ 4) (n : ℕ) :
    Tendsto (fun z => orbit c n z / z ^ 2 ^ n) (Bornology.cobounded ℂ) (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ρ, -, hρ⟩ := exists_far n (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop ρ] with z hz
  rw [dist_eq_norm]
  exact (hρ c z hc hz).trans_le (min_le_left _ _)

theorem mem_slitPlane_of_near_one {w : ℂ} (h : ‖w - 1‖ < 1) : w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have := (abs_lt.1 ((Complex.abs_re_le_norm (w - 1)).trans_lt h)).1
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith

/-- Outside a sublevel set of the escape rate that contains the critical point,
`orbit c n z / z ^ 2 ^ n` has a continuous logarithm, equal to the principal one far out. -/
theorem exists_normalized_log {c : ℂ} {s ρ : ℝ} {n : ℕ} (hc : ‖c‖ ≤ 4) (h0 : escape c 0 < s)
    (hs : s < parameterEscape c) (h6 : 6 ≤ ρ)
    (hρ : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖orbit c n z / z ^ 2 ^ n - 1‖ < 1) :
    ∃ l : ℂ → ℂ, ContinuousOn l {z | s < escape c z} ∧
      (∀ z, s < escape c z → Complex.exp (l z) = orbit c n z / z ^ 2 ^ n) ∧
      ∀ z, ρ ≤ ‖z‖ → l z = Complex.log (orbit c n z / z ^ 2 ^ n) := by
  obtain ⟨b, hb1, hb2⟩ := exists_between h0
  obtain ⟨N, R, hR, hcR, hN1, hN2⟩ := exists_iterate_level (c := c) (escape_nonneg c 0) hb1
  have hcont : Continuous fun w => orbit c N w :=
    (orbit_continuous N).comp (Continuous.prodMk_right c)
  have hesc : Continuous fun w => escape c w := continuous_escape_right c
  set D : Set ℂ := {z | ‖orbit c N z‖ ≤ R} with hD
  have hDpre : IsPreconnected D := isPreconnected_sublevel hR hcR N (hN1 0 le_rfl)
  have hD0 : (0 : ℂ) ∈ D := hN1 0 le_rfl
  have hDcomp : IsCompact D := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      (isClosed_le hcont.norm continuous_const) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    have key : ∀ k, R < ‖orbit c k z‖ := by
      intro k
      induction k with
      | zero => exact not_le.1 h
      | succ k ih => exact lt_norm_step hR hcR ih
    exact absurd hz (not_le.2 (key N))
  have hdisj : Disjoint D {z | s ≤ escape c z} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact absurd ((hN2 z hz).trans_lt hb2) (not_lt.2 hz')
  obtain ⟨d, hd0, hd⟩ := hdisj.exists_thickenings hDcomp (isClosed_le continuous_const hesc)
  have hdist : ∀ a ∈ D, ∀ z ∈ {z | s < escape c z}, d ≤ ‖z - a‖ := by
    intro a ha z hz
    by_contra hcon
    refine Set.disjoint_left.1 hd (Metric.mem_thickening_iff.2 ⟨a, ha, ?_⟩)
      (Metric.self_subset_thickening hd0 _ (show s ≤ escape c z from le_of_lt hz))
    rw [dist_eq_norm]; exact not_le.1 hcon
  obtain ⟨m, hm1, hm2⟩ := exists_roots c n
  have hmD : ∀ a ∈ m, a ∈ D := by
    intro a ha
    refine hN1 a (escape_of_orbit_eq_zero (n := n) ?_)
    rw [hm2]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)
  obtain ⟨l, hl1, hl2, hl3⟩ := hasLog_multiset hDpre hD0 hd0 hdist m hmD
  have hl2' : ∀ z, s < escape c z → Complex.exp (l z) = orbit c n z / z ^ 2 ^ n := by
    intro z hz
    rw [hl2 z hz, hm1, hm2]
  refine ⟨l, hl1, hl2', fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have hray : ∀ t ∈ Ici (1 : ℝ), ρ ≤ ‖(t : ℂ) * z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht)]
    nlinarith [mem_Ici.1 ht]
  have hrayΩ : ∀ t ∈ Ici (1 : ℝ), s < escape c ((t : ℂ) * z) := fun t ht =>
    hs.trans_le (parameterEscape_le_escape hc (h6.trans (hray t ht)))
  have hmul : Continuous fun t : ℝ => (t : ℂ) * z := by fun_prop
  have hne : ∀ t ∈ Ici (1 : ℝ), (t : ℂ) * z ≠ 0 := fun t ht =>
    norm_pos_iff.1 (by linarith [hray t ht])
  have hoc : Continuous fun w => orbit c n w :=
    (orbit_continuous n).comp (Continuous.prodMk_right c)
  have hgc : ContinuousOn (fun t : ℝ => l ((t : ℂ) * z) -
      Complex.log (orbit c n ((t : ℂ) * z) / ((t : ℂ) * z) ^ 2 ^ n)) (Ici 1) := by
    refine (hl1.comp hmul.continuousOn hrayΩ).sub (ContinuousOn.clog ?_ fun t ht =>
      mem_slitPlane_of_near_one (hρ _ (hray t ht)))
    exact (hoc.comp hmul).continuousOn.div (hmul.pow _).continuousOn
      fun t ht => pow_ne_zero _ (hne t ht)
  have hg1 : ∀ t ∈ Ici (1 : ℝ), Complex.exp (l ((t : ℂ) * z) -
      Complex.log (orbit c n ((t : ℂ) * z) / ((t : ℂ) * z) ^ 2 ^ n)) = 1 := by
    intro t ht
    have h1 := Complex.slitPlane_ne_zero (mem_slitPlane_of_near_one (hρ _ (hray t ht)))
    rw [Complex.exp_sub, hl2' _ (hrayΩ t ht), Complex.exp_log h1, div_self h1]
  have hcob : Tendsto (fun t : ℝ => (t : ℂ) * z) atTop (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have h1 : Tendsto (fun t : ℝ => t * ‖z‖) atTop atTop := tendsto_id.atTop_mul_const hz0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have hlim : Tendsto (fun t : ℝ => l ((t : ℂ) * z) -
      Complex.log (orbit c n ((t : ℂ) * z) / ((t : ℂ) * z) ^ 2 ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => l ((t : ℂ) * z)) atTop (𝓝 0) := by
      refine hl3.comp (tendsto_inf.2 ⟨hcob, tendsto_principal.2 ?_⟩)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using hrayΩ t ht
    have h2 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp
      ((tendsto_ratio hc n).comp hcob)
    rw [Complex.log_one] at h2
    simpa using h1.sub h2
  have hconst : ∀ t ∈ Ici (1 : ℝ), l ((t : ℂ) * z) -
      Complex.log (orbit c n ((t : ℂ) * z) / ((t : ℂ) * z) ^ 2 ^ n) =
      l z - Complex.log (orbit c n z / z ^ 2 ^ n) := by
    intro t ht
    simpa using eq_of_exp_eq_one isPreconnected_Ici hgc hg1 ht (mem_Ici.2 le_rfl)
  have : l z - Complex.log (orbit c n z / z ^ 2 ^ n) = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using (hconst t ht).symm
  exact sub_eq_zero.1 this

/-- On the complement of the Mandelbrot set, `orbit c n c / c ^ 2 ^ n` has a continuous
logarithm. In other words, the winding number of the `n`-th iterate of the critical value
along a loop of escaping parameters is `2 ^ n` times that of the parameter. -/
theorem exists_parameter_log (n : ℕ) : ∃ L : ℂ → ℂ,
    ContinuousOn L {c | ‖c‖ < 4 ∧ 0 < parameterEscape c} ∧
    ∀ c, ‖c‖ < 4 → 0 < parameterEscape c → Complex.exp (L c) = orbit c n c / c ^ 2 ^ n := by
  classical
  obtain ⟨ρ, h6, hρ⟩ := exists_far n 1 one_pos le_rfl
  have hex : ∀ c : ℂ, ∃ l : ℂ → ℂ, ‖c‖ < 4 → 0 < parameterEscape c →
      ContinuousOn l {z | 3 / 4 * parameterEscape c < escape c z} ∧
      (∀ z, 3 / 4 * parameterEscape c < escape c z →
        Complex.exp (l z) = orbit c n z / z ^ 2 ^ n) ∧
      ∀ z, ρ ≤ ‖z‖ → l z = Complex.log (orbit c n z / z ^ 2 ^ n) := by
    intro c
    by_cases h : ‖c‖ < 4 ∧ 0 < parameterEscape c
    · obtain ⟨l, hl⟩ := exists_normalized_log (c := c) (s := 3 / 4 * parameterEscape c) (n := n)
        h.1.le (by have := parameterEscape_critical c; linarith [h.2]) (by linarith [h.2]) h6
        fun z hz => hρ c z h.1.le hz
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose l hl using hex
  have hself : ∀ c, 0 < parameterEscape c → 3 / 4 * parameterEscape c < escape c c := by
    intro c hc
    change _ < parameterEscape c
    linarith
  refine ⟨fun c => l c c, ?_, fun c h1 h2 => (hl c h1 h2).2.1 c (hself c h2)⟩
  have hUo : IsOpen {c : ℂ | ‖c‖ < 4 ∧ 0 < parameterEscape c} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const parameterEscape_continuous)
  intro a ha
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨la1, la2, la3⟩ := hl a ha.1 ha.2
  set s := 3 / 4 * parameterEscape a with hs
  have hea : Continuous fun w => escape a w := continuous_escape_right a
  have hnear : ∀ᶠ c in 𝓝 a, s < escape a c :=
    (isOpen_lt continuous_const hea).mem_nhds (hself a ha.2)
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  obtain ⟨T, hT1, hT2, haT, hT3, w, hwT, hw⟩ := exists_escape_path (c := a) (z := a) (s := s)
    (by have := ha.2; positivity) (hself a ha.2) ρ
  set K := Metric.closedBall a r ∪ T with hK
  have hKc : IsCompact K := (isCompact_closedBall a r).union hT1
  have hKp : IsPreconnected K := (convex_closedBall a r).isPreconnected.union a
    (Metric.mem_closedBall_self hr0.le) haT hT2
  have hKs : ∀ z ∈ K, s < escape a z := fun z hz => hz.elim (fun h => hr h) (hT3 z)
  have hne : ∀ z ∈ K, orbit a n z ≠ 0 := by
    intro z hz h
    have h1 := escape_of_orbit_eq_zero h
    have h2 := hKs z hz
    have h3 := parameterEscape_critical a
    have := ha.2
    simp only [hs] at h2
    linarith
  have hne0 : ∀ z ∈ K, z ≠ 0 := by
    rintro z hz rfl
    have h2 := hKs 0 hz
    have h3 := parameterEscape_critical a
    have := ha.2
    simp only [hs] at h2
    linarith
  have e1 : ∀ᶠ c in 𝓝 a, ∀ z ∈ K, 3 / 4 * parameterEscape c < escape c z := by
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    refine (isOpen_lt ?_ escape_continuous).mem_nhds (hKs z hz)
    exact continuous_const.mul (parameterEscape_continuous.comp continuous_fst)
  have hq : ∀ z ∈ K, ContinuousAt (fun x : ℂ × ℂ => orbit x.1 n x.2 / orbit a n x.2) (a, z) := by
    intro z hz
    refine (orbit_continuous n).continuousAt.div ?_ (hne z hz)
    exact ((orbit_continuous n).comp (continuous_const.prodMk continuous_snd)).continuousAt
  have e2 : ∀ᶠ c in 𝓝 a, ∀ z ∈ K, ‖orbit c n z / orbit a n z - 1‖ < 1 := by
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    have h1 := (hq z hz).tendsto
    simp only [div_self (hne z hz)] at h1
    filter_upwards [h1 (Metric.ball_mem_nhds 1 one_pos)] with x hx
    simpa [dist_eq_norm] using hx
  have hwK : w ∈ K := Or.inr hwT
  have e3 : ∀ᶠ c in 𝓝 a, ‖Complex.log (orbit c n w / w ^ 2 ^ n) -
      Complex.log (orbit a n w / w ^ 2 ^ n) - Complex.log (orbit c n w / orbit a n w)‖ <
      2 * Real.pi := by
    have hoc : Continuous fun c => orbit c n w :=
      (orbit_continuous n).comp (continuous_id.prodMk continuous_const)
    have h1 : ContinuousAt (fun c => Complex.log (orbit c n w / w ^ 2 ^ n) -
        Complex.log (orbit a n w / w ^ 2 ^ n) - Complex.log (orbit c n w / orbit a n w)) a := by
      refine ((ContinuousAt.clog (hoc.continuousAt.div_const _) ?_).sub
        continuousAt_const).sub (ContinuousAt.clog (hoc.continuousAt.div_const _) ?_)
      · exact mem_slitPlane_of_near_one (hρ a w ha.1.le hw)
      · simp [div_self (hne w hwK)]
    have h2 := h1.norm.tendsto
    simp only [sub_self, div_self (hne w hwK), Complex.log_one, norm_zero] at h2
    exact h2 (gt_mem_nhds (by positivity))
  have e4 : ∀ᶠ c in 𝓝 a, c ∈ Metric.closedBall a r := Metric.closedBall_mem_nhds a hr0
  have e5 : ∀ᶠ c in 𝓝 a, ‖c‖ < 4 ∧ 0 < parameterEscape c := hUo.mem_nhds ha
  have hkey : ∀ᶠ c in 𝓝 a, l a c + Complex.log (orbit c n c / orbit a n c) = l c c := by
    filter_upwards [e1, e2, e3, e4, e5] with c h1 h2 h3 h4 h5
    obtain ⟨lc1, lc2, lc3⟩ := hl c h5.1 h5.2
    have hoc : Continuous fun z => orbit c n z :=
      (orbit_continuous n).comp (Continuous.prodMk_right c)
    have hoa : Continuous fun z => orbit a n z :=
      (orbit_continuous n).comp (Continuous.prodMk_right a)
    have hg : ContinuousOn (fun z => l c z - l a z -
        Complex.log (orbit c n z / orbit a n z)) K :=
      ((lc1.mono h1).sub (la1.mono hKs)).sub (ContinuousOn.clog
        (hoc.continuousOn.div hoa.continuousOn hne) fun z hz => mem_slitPlane_of_near_one (h2 z hz))
    have hg1 : ∀ z ∈ K, Complex.exp (l c z - l a z -
        Complex.log (orbit c n z / orbit a n z)) = 1 := by
      intro z hz
      have k1 := Complex.slitPlane_ne_zero (mem_slitPlane_of_near_one (h2 z hz))
      have k2 := hne z hz
      have k3 : orbit c n z ≠ 0 := fun h => k1 (by rw [h, zero_div])
      have k4 : z ^ 2 ^ n ≠ 0 := pow_ne_zero _ (hne0 z hz)
      rw [Complex.exp_sub, Complex.exp_sub, lc2 z (h1 z hz), la2 z (hKs z hz), Complex.exp_log k1]
      field_simp
    have hw0 : l c w - l a w - Complex.log (orbit c n w / orbit a n w) = 0 := by
      refine eq_zero_of_exp_eq_one (hg1 w hwK) ?_
      rw [lc3 w hw, la3 w hw]
      exact h3
    have := eq_of_exp_eq_one hKp hg hg1 (Or.inl h4) hwK
    rw [hw0] at this
    linear_combination -this
  refine ContinuousAt.congr ?_ hkey
  have haK : a ∈ K := Or.inr haT
  refine ContinuousAt.add ?_ (ContinuousAt.clog ?_ ?_)
  · exact la1.continuousAt ((isOpen_lt continuous_const hea).mem_nhds (hself a ha.2))
  · exact (hq a haK).comp (f := fun c : ℂ => (c, c)) (continuous_id.prodMk continuous_id).continuousAt
  · simp [div_self (hne a haK)]
/-- A product of `k` linear factors with a continuous logarithm on a large circle has `k = 0`. -/
theorem card_eq_zero_of_log {m : Multiset ℂ} (hm : ∀ a ∈ m, ‖a‖ ≤ 4) {E : ℂ → ℂ}
    (hE : Continuous E) (h : ∀ c : ℂ, ‖c‖ = 10 →
      Complex.exp (E c) = (m.map fun a => c - a).prod) : Multiset.card m = 0 := by
  have hlog : ∃ l : ℂ → ℂ, ContinuousOn l {c | ‖c‖ = 10} ∧ ∀ c, ‖c‖ = 10 →
      Complex.exp (l c) = (m.map fun a => c - a).prod / c ^ Multiset.card m := by
    clear h
    induction m using Multiset.induction_on with
    | empty => exact ⟨fun _ => 0, continuousOn_const, fun c _ => by simp⟩
    | cons a m ih =>
      obtain ⟨l, h1, h2⟩ := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
      have ha := hm a (Multiset.mem_cons_self a m)
      have hne : ∀ c : ℂ, ‖c‖ = 10 → c ≠ 0 := fun c hc => norm_pos_iff.1 (by rw [hc]; norm_num)
      have hs : ∀ c : ℂ, ‖c‖ = 10 → (c - a) / c ∈ Complex.slitPlane := by
        intro c hc
        refine mem_slitPlane_of_near_one ?_
        have : (c - a) / c - 1 = -a / c := by field_simp [hne c hc]; ring
        rw [this, norm_div, norm_neg, hc, div_lt_one (by norm_num)]
        linarith
      refine ⟨fun c => Complex.log ((c - a) / c) + l c, ?_, fun c hc => ?_⟩
      · refine (ContinuousOn.clog ?_ fun c hc => hs c hc).add h1
        exact (continuousOn_id.sub continuousOn_const).div continuousOn_id fun c hc => hne c hc
      · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs c hc)), h2 c hc]
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        rw [div_mul_div_comm]
  obtain ⟨l, h1, h2⟩ := hlog
  set k := Multiset.card m with hk
  have hcirc : ∀ t : ℝ, ‖(10 : ℂ) * Complex.exp (t * Complex.I)‖ = 10 := by
    intro t; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hcc : Continuous fun t : ℝ => (10 : ℂ) * Complex.exp (t * Complex.I) := by fun_prop
  -- subtracting the logarithms leaves the angle `k * t`, up to a constant
  have hg : ContinuousOn (fun t : ℝ => E (10 * Complex.exp (t * Complex.I)) -
      l (10 * Complex.exp (t * Complex.I)) - k * (Complex.log 10 + t * Complex.I)) univ := by
    refine (((hE.comp hcc).continuousOn).sub (h1.comp hcc.continuousOn fun t _ => hcirc t)).sub ?_
    fun_prop
  have hne : ∀ c : ℂ, ‖c‖ = 10 → (m.map fun a => c - a).prod ≠ 0 := by
    intro c hc h0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
    have := hm a ha
    rw [← sub_eq_zero.1 ha0, hc] at this
    norm_num at this
  have hg1 : ∀ t ∈ (univ : Set ℝ), Complex.exp (E (10 * Complex.exp (t * Complex.I)) -
      l (10 * Complex.exp (t * Complex.I)) - k * (Complex.log 10 + t * Complex.I)) = 1 := by
    intro t _
    have h3 : Complex.exp ((k : ℂ) * (Complex.log 10 + t * Complex.I)) =
        (10 * Complex.exp (t * Complex.I)) ^ k := by
      rw [Complex.exp_nat_mul, Complex.exp_add, Complex.exp_log (by norm_num)]
    have h4 : (10 * Complex.exp (t * Complex.I) : ℂ) ^ k ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    rw [Complex.exp_sub, Complex.exp_sub, h _ (hcirc t), h2 _ (hcirc t), h3]
    have := hne _ (hcirc t)
    field_simp
  have h5 := eq_of_exp_eq_one isPreconnected_univ hg hg1 (mem_univ (0 : ℝ)) (mem_univ (2 * Real.pi))
  have h6 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [Complex.exp_two_pi_mul_I]; simp
  rw [h6] at h5
  have h7 : (k : ℂ) * ((2 * Real.pi : ℝ) * Complex.I) = 0 := by
    push_cast at h5 ⊢
    linear_combination h5
  have h8 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)) Complex.I_ne_zero
  exact_mod_cast (mul_eq_zero.1 h7).resolve_right h8

open Polynomial in
/-- The `n`-th iterate of the critical value, as a polynomial in the parameter. -/
theorem exists_parameter_roots (n : ℕ) : ∃ m : Multiset ℂ,
    ∀ c, orbit c n c = (m.map fun a => c - a).prod := by
  have h : ∃ p : ℂ[X], p.Monic ∧ p.natDegree = 2 ^ n ∧ ∀ c, p.eval c = orbit c n c := by
    induction n with
    | zero => exact ⟨X, monic_X, by simp, fun c => by simp [orbit]⟩
    | succ n ih =>
      obtain ⟨p, h1, h2, h3⟩ := ih
      have hd : (X : ℂ[X]).degree < (p ^ 2).degree := by
        rw [degree_X, degree_eq_natDegree (h1.pow 2).ne_zero, natDegree_pow, h2] 
        have : 1 < 2 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
        exact_mod_cast this
      refine ⟨p ^ 2 + X, (h1.pow 2).add_of_left hd, ?_, fun c => by simp [orbit, h3]⟩
      rw [natDegree_add_eq_left_of_degree_lt hd, natDegree_pow, h2, pow_succ']
  obtain ⟨p, h1, -, h3⟩ := h
  refine ⟨p.roots, fun c => ?_⟩
  rw [← h3, (IsAlgClosed.splits p).eval_eq_prod_roots_of_monic h1]

/-- If the Mandelbrot set splits into a compact part `A` and a closed part that contains `0`,
then no iterate of the critical value vanishes at a parameter in `A`. -/
theorem orbit_ne_zero_of_split {A B : Set ℂ} (hA : IsCompact A) (hB : IsClosed B)
    (hAB : Disjoint A B) (h0 : (0 : ℂ) ∈ B) (hcov : ∀ c, parameterEscape c = 0 ↔ c ∈ A ∪ B)
    (hA3 : ∀ c ∈ A, ‖c‖ ≤ 3) (n : ℕ) : ∀ c ∈ A, orbit c n c ≠ 0 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  obtain ⟨δ', hδ'0, hδ'⟩ := hAB.exists_thickenings hA hB
  set δ := min δ' (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ'0 (by norm_num)
  -- `V` is a neighborhood of `A` that misses `B`
  have hV : ∀ c, Metric.infDist c A < δ → c ∉ B ∧ ‖c‖ < 4 := by
    intro c hc
    obtain ⟨a, ha, hca⟩ := (Metric.infDist_lt_iff hAne).1 hc
    refine ⟨fun hcB => Set.disjoint_left.1 hδ' (Metric.mem_thickening_iff.2
      ⟨a, ha, hca.trans_le (min_le_left _ _)⟩) (Metric.self_subset_thickening hδ'0 _ hcB), ?_⟩
    have h1 : dist c a < 1 / 2 := hca.trans_le (min_le_right _ _)
    have h2 := hA3 a ha
    rw [dist_eq_norm] at h1
    have h3 := norm_sub_norm_le c a
    linarith
  have hpos : ∀ c, c ∉ A → c ∉ B → 0 < parameterEscape c := by
    intro c h1 h2
    refine lt_of_le_of_ne (escape_nonneg _ _) fun h => ?_
    exact ((hcov c).1 h.symm).elim h1 h2
  obtain ⟨L, hL1, hL2⟩ := exists_parameter_log n
  obtain ⟨m, hm⟩ := exists_parameter_roots n
  have hroot : ∀ a ∈ m, orbit a n a = 0 := fun a ha => by
    rw [hm]; exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)
  have hrootM : ∀ a ∈ m, a ∈ A ∪ B := by
    intro a ha
    rw [← hcov]
    have h1 := escape_of_orbit_eq_zero (hroot a ha)
    have h2 := parameterEscape_critical a
    have h3 := escape_nonneg a 0
    change parameterEscape a ≤ _ at h1
    linarith
  set mA := m.filter (· ∈ A) with hmA
  set mB := m.filter (fun a => ¬ a ∈ A) with hmB
  have hprod : ∀ c, orbit c n c = (mA.map fun a => c - a).prod * (mB.map fun a => c - a).prod := by
    intro c
    rw [hm, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hZ : ∀ c, c ∉ A → (mA.map fun a => c - a).prod ≠ 0 := by
    intro c hc h
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    rw [sub_eq_zero.1 ha0] at hc
    exact hc (Multiset.mem_filter.1 ha).2
  have hu : ∀ c, c ∉ B → (mB.map fun a => c - a).prod ≠ 0 := by
    intro c hc h
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    rw [sub_eq_zero.1 ha0] at hc
    have h1 := Multiset.mem_filter.1 ha
    exact hc ((hrootM a h1.1).resolve_left h1.2)
  have hZc : ∀ M : Multiset ℂ, Continuous fun c : ℂ => (M.map fun a => c - a).prod := by
    intro M
    exact continuous_multiset_prod M fun a _ => by fun_prop
  -- a cutoff that is `1` near `A` and `0` outside `V`
  set χ : ℂ → ℝ := fun c => max 0 (min 1 (2 - 3 * Metric.infDist c A / δ)) with hχ
  have hχc : Continuous χ := by
    have := Metric.continuous_infDist_pt (α := ℂ) A
    simp only [hχ]; fun_prop
  have hχ1 : ∀ c, Metric.infDist c A < δ / 3 → χ c = 1 := by
    intro c hc
    have : 3 * Metric.infDist c A / δ < 1 := by rw [div_lt_one hδ0]; linarith
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ c, 2 * δ / 3 < Metric.infDist c A → χ c = 0 := by
    intro c hc
    have : 2 < 3 * Metric.infDist c A / δ := by rw [lt_div_iff₀ hδ0]; linarith
    simp only [hχ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  set ψ : ℂ → ℂ := fun c => if c ∈ A then (mB.map fun a => c - a).prod / c ^ 2 ^ n
    else Complex.exp (χ c * L c) / (mA.map fun a => c - a).prod with hψ
  have hψ0 : ∀ c, ψ c ≠ 0 := by
    intro c
    by_cases hc : c ∈ A
    · have hcB : c ∉ B := Set.disjoint_left.1 hAB hc
      simp only [hψ, if_pos hc]
      exact div_ne_zero (hu c hcB) (pow_ne_zero _ (by rintro rfl; exact hcB h0))
    · simp only [hψ, if_neg hc]
      exact div_ne_zero (Complex.exp_ne_zero _) (hZ c hc)
  have hnearA : ∀ c, Metric.infDist c A < δ / 3 →
      ψ c = (mB.map fun a => c - a).prod / c ^ 2 ^ n := by
    intro c hc
    by_cases hcA : c ∈ A
    · simp only [hψ, if_pos hcA]
    · obtain ⟨hcB, hc4⟩ := hV c (by linarith)
      simp only [hψ, if_neg hcA, hχ1 c hc, Complex.ofReal_one, one_mul]
      rw [hL2 c hc4 (hpos c hcA hcB), hprod c]
      have := hZ c hcA
      field_simp
  have hψc : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro c
    by_cases hc : Metric.infDist c A < δ / 3
    · obtain ⟨hcB, -⟩ := hV c (by linarith)
      have hev : ∀ᶠ x in 𝓝 c, Metric.infDist x A < δ / 3 :=
        (isOpen_lt (Metric.continuous_infDist_pt A) continuous_const).mem_nhds hc
      refine ContinuousAt.congr (f := fun x => (mB.map fun a => x - a).prod / x ^ 2 ^ n) ?_
        (hev.mono fun x hx => (hnearA x hx).symm)
      exact (hZc mB).continuousAt.div (continuous_pow _).continuousAt
        (pow_ne_zero _ (by rintro rfl; exact hcB h0))
    · have hcA : c ∉ A := fun h => hc (by rw [Metric.infDist_zero_of_mem h]; positivity)
      have hev : ∀ᶠ x in 𝓝 c, x ∉ A := hA.isClosed.isOpen_compl.mem_nhds hcA
      refine ContinuousAt.congr
        (f := fun x => Complex.exp (χ x * L x) / (mA.map fun a => x - a).prod) ?_
        (hev.mono fun x hx => by simp only [hψ, if_neg hx])
      refine ContinuousAt.div (ContinuousAt.cexp ?_) (hZc mA).continuousAt (hZ c hcA)
      by_cases hc' : Metric.infDist c A < δ
      · obtain ⟨hcB, hc4⟩ := hV c hc'
        have hUo : IsOpen {c : ℂ | ‖c‖ < 4 ∧ 0 < parameterEscape c} :=
          (isOpen_lt continuous_norm continuous_const).inter
            (isOpen_lt continuous_const parameterEscape_continuous)
        exact (Complex.continuous_ofReal.comp hχc).continuousAt.mul
          (hL1.continuousAt (hUo.mem_nhds ⟨hc4, hpos c hcA hcB⟩))
      · have h1 : ∀ᶠ x in 𝓝 c, 2 * δ / 3 < Metric.infDist x A :=
          (isOpen_lt continuous_const (Metric.continuous_infDist_pt A)).mem_nhds
            (by change 2 * δ / 3 < Metric.infDist c A; linarith [not_lt.1 hc'])
        refine ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const
          (h1.mono fun x hx => by simp [hχ0 x hx])
  have hsc : IsSimplyConnected (univ : Set ℂ) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (univ : Set ℂ)
    infer_instance
  obtain ⟨E, hE1, hE2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hψc.continuousOn
    (by rintro ⟨c, -, hc⟩; exact hψ0 c hc)
  have hE1' : Continuous E := continuousOn_univ.1 hE1
  have hcard : Multiset.card mA = 0 := by
    refine card_eq_zero_of_log (E := fun c => -E c)
      (fun a ha => (hA3 a (Multiset.mem_filter.1 ha).2).trans (by norm_num)) hE1'.neg ?_
    intro c hc
    have hcδ : δ ≤ Metric.infDist c A := by
      by_contra h
      have := (hV c (not_le.1 h)).2
      rw [hc] at this; norm_num at this
    have hcA : c ∉ A := fun h => by
      rw [Metric.infDist_zero_of_mem h] at hcδ; linarith
    have h1 : Complex.exp (E c) = ψ c := hE2 (mem_univ c)
    rw [Complex.exp_neg, h1]
    simp only [hψ, if_neg hcA, hχ0 c (by linarith)]
    simp
  intro c hc h
  have hcm : c ∈ mA := by
    refine Multiset.mem_filter.2 ⟨?_, hc⟩
    rw [hm] at h
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    rwa [sub_eq_zero.1 ha0]
  rw [Multiset.card_eq_zero.1 hcard] at hcm
  exact absurd hcm (Multiset.notMem_zero c)

/-- The parameters whose escape rate is zero form a connected set. -/
theorem isPreconnected_parameterEscape_zero (h3 : ∀ c, parameterEscape c = 0 → ‖c‖ ≤ 3) :
    IsPreconnected {c : ℂ | parameterEscape c = 0} := by
  have hclosed : IsClosed {c : ℂ | parameterEscape c = 0} :=
    isClosed_eq parameterEscape_continuous continuous_const
  have hzero : parameterEscape 0 = 0 := by
    rw [parameterEscape_zero_iff]
    refine ⟨0, fun n => ?_⟩
    have : orbit 0 n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [orbit, ih]
    simp [this]
  -- one of two closed pieces contains `0`, and the other one is empty
  have main : ∀ A B : Set ℂ, IsClosed A → IsClosed B → Disjoint A B → (0 : ℂ) ∈ B →
      {c : ℂ | parameterEscape c = 0} = A ∪ B → A = ∅ := by
    intro A B hA hB hAB h0 hcov
    by_contra hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hAM : ∀ c ∈ A, parameterEscape c = 0 := fun c hc => by
      have : c ∈ A ∪ B := Or.inl hc
      rwa [← hcov] at this
    have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset hA
      fun c hc => mem_closedBall_zero_iff.2 (h3 c (hAM c hc))
    obtain ⟨δ, hδ0, hδ⟩ := hAB.exists_thickenings hAc hB
    set V := Metric.thickening (δ / 2) A with hV
    have hVcl : closure V ⊆ Metric.thickening δ A :=
      (Metric.closure_thickening_subset_cthickening _ _).trans
        (Metric.cthickening_subset_thickening' hδ0 (by linarith) A)
    have hVB : ∀ c ∈ closure V, c ∉ B := fun c hc hcB =>
      Set.disjoint_left.1 hδ (hVcl hc) (Metric.self_subset_thickening hδ0 _ hcB)
    have haV : a ∈ V := Metric.self_subset_thickening (by linarith) _ ha
    have hVb : Bornology.IsBounded V := hAc.isBounded.thickening
    have hfrc : IsCompact (frontier V) :=
      hVb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hfrpos : ∀ c ∈ frontier V, 0 < parameterEscape c := by
      intro c hc
      refine lt_of_le_of_ne (escape_nonneg _ _) fun h => ?_
      have : c ∈ A ∪ B := by rw [← hcov]; exact h.symm
      rcases this with h1 | h1
      · rw [Metric.isOpen_thickening.frontier_eq] at hc
        exact hc.2 (Metric.self_subset_thickening (by linarith) _ h1)
      · exact hVB c (frontier_subset_closure hc) h1
    -- for a large `n` the iterate is large on the frontier
    have hbig : ∃ n : ℕ, ∀ c ∈ frontier V, 5 < ‖orbit c n c‖ := by
      rcases (frontier V).eq_empty_or_nonempty with he | hnee
      · exact ⟨0, by simp [he]⟩
      obtain ⟨c₀, hc₀, hmin⟩ := hfrc.exists_isMinOn hnee parameterEscape_continuous.continuousOn
      set g := parameterEscape c₀ with hg
      have hg0 : 0 < g := hfrpos c₀ hc₀
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hfrc.isBounded
      obtain ⟨N, hN⟩ := escape_uniform C (g / 2) (by positivity)
      have hw : ∀ᶠ n in atTop, weight n * Real.log 5 < g / 2 := by
        have := weight_tendsto.mul_const (Real.log 5)
        rw [zero_mul] at this
        exact this.eventually_lt_const (by positivity)
      obtain ⟨n, hn1, hn2⟩ := (hw.and (eventually_ge_atTop N)).exists
      refine ⟨n, fun c hc => ?_⟩
      have h1 := (abs_lt.1 (hN n hn2 c c (hC c hc))).1
      have h2 : g ≤ escape c c := hmin hc
      have h3 : weight n * Real.log 5 < weight n * logSize (orbit c n c) := by
        have : approx c c n = weight n * logSize (orbit c n c) := rfl
        rw [← this]; linarith
      have h4 : Real.log 5 < logSize (orbit c n c) := lt_of_mul_lt_mul_left h3 (weight_pos n).le
      have h5 : 5 < size (orbit c n c) := (Real.log_lt_log_iff (by norm_num) (size_pos _)).1 h4
      rcases lt_max_iff.1 h5 with h | h
      · norm_num at h
      · exact h
    obtain ⟨n, hn⟩ := hbig
    have hnz := orbit_ne_zero_of_split hAc hB hAB h0
      (fun c => by rw [← hcov]; rfl) (fun c hc => h3 c (hAM c hc)) n
    have hnzV : ∀ c ∈ closure V, orbit c n c ≠ 0 := by
      intro c hc h
      have hesc := escape_of_orbit_eq_zero h
      have h2 := parameterEscape_critical c
      have h4 := escape_nonneg c 0
      change parameterEscape c ≤ _ at hesc
      have : c ∈ A ∪ B := by
        rw [← hcov]; change parameterEscape c = 0; linarith
      exact this.elim (fun hcA => hnz c hcA h) (hVB c hc)
    have hdiff : Differentiable ℂ fun c => orbit c n c := by
      clear hn hnz hnzV
      induction n with
      | zero => exact differentiable_id
      | succ n ih => exact (ih.pow 2).add differentiable_id
    have hinv : DiffContOnCl ℂ (fun c => (orbit c n c)⁻¹) V :=
      hdiff.diffContOnCl.inv hnzV
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hVb hinv (C := 1 / 5)
      (fun c hc => by
        rw [norm_inv, one_div]
        exact inv_anti₀ (by norm_num) (hn c hc).le) (subset_closure haV)
    have hb := escape_zero_orbit_bound a a (hAM a ha) n
    have ha3 := h3 a (hAM a ha)
    have hpos : 0 < ‖orbit a n a‖ := norm_pos_iff.2 (hnz a ha)
    rw [norm_inv, one_div, inv_le_inv₀ hpos (by norm_num)] at hle
    linarith
  rw [isPreconnected_closed_iff]
  intro u v hu hv hcov hu1 hv1
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  set S := {c : ℂ | parameterEscape c = 0} with hS
  have hd : Disjoint (S ∩ u) (S ∩ v) := by
    rw [Set.disjoint_left]
    rintro c ⟨h1, h2⟩ ⟨-, h4⟩
    exact Set.eq_empty_iff_forall_notMem.1 hne c ⟨h1, h2, h4⟩
  have hun : S = (S ∩ u) ∪ (S ∩ v) := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hcov]
  have h0S : (0 : ℂ) ∈ S := hzero
  rcases hcov h0S with h | h
  · have := main _ _ (hclosed.inter hv) (hclosed.inter hu) hd.symm ⟨h0S, h⟩
      (by rw [Set.union_comm]; exact hun)
    exact hv1.ne_empty this
  · have := main _ _ (hclosed.inter hu) (hclosed.inter hv) hd ⟨h0S, h⟩ hun
    exact hu1.ne_empty this

/-- **The Mandelbrot set is connected.** -/
theorem mandelbrot_isConnected : IsConnected QuadraticTwinMLC.mandelbrot := by
  have h := isPreconnected_parameterEscape_zero fun c hc =>
    QuadraticTwinMLC.mandelbrot_norm_le_three
      (by rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape]; exact hc)
  rw [← QuadraticTwinMLC.mandelbrot_eq_zero_escape] at h
  refine ⟨⟨0, 0, fun n => ?_⟩, h⟩
  have : orbit 0 n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [orbit, ih]
  simp [this]

end MandelbrotConnected
