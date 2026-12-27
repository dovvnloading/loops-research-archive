import FastSatelliteParameters

/-!
# Small connected neighborhoods at the edges of hyperbolic components

Let `f_c^P` have a fixed point with multiplier `μ`, where `‖μ‖ = 1` and no power of `μ` is one.  Then
the Mandelbrot set has small connected neighborhoods at `c`.

1. `drift_eq_of_common_point`, `rate_unique`: all rays that land at one repelling point turn at the
   same rate, because two of them would cross otherwise.  `exists_zero_of_sides` is the topological
   fact behind this.
2. `Rooted`: so a repelling point fixed by `f_c^P` has a root of unity attached to it.  It is close to
   the multiplier when the period of the rays is large (`Rooted.near`), and also when the modulus of
   the multiplier is close to one (`Rooted.near_circle`).  It is constant along connected sets of
   parameters (`rooted_constant`).
3. `exists_small_pieces`: next to `c` that root of unity is close to `μ`, so its order is large.  Hence
   connected sets of parameters where the point is repelling are small.
4. `exists_connected_to_boundary`, `exists_bridge`: each of these is joined, by a small connected
   set, to the part where the point is not repelling.  That part is connected near `c`
   (`exists_connected_side`).
5. `shrinking_connected_nhds_of_nonrepelling`: the conclusion, for `‖μ‖ ≤ 1`.
   `exists_edge_parameter` shows that the closure of every component has such parameters.
-/

open Set Filter Topology QuadraticEscape
namespace ComponentEdges
open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites AttractingParameters
open RepellingLanding

/-- A continuous map of a rectangle to the plane that sends the left side to the left, the right
side to the right, the lower side down and the upper side up has a zero. -/
theorem exists_zero_of_sides {F : ℂ → ℂ} (hF : Continuous F) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hl : ∀ y ∈ Icc c d, (F ⟨a, y⟩).re < 0) (hr : ∀ y ∈ Icc c d, 0 < (F ⟨b, y⟩).re)
    (hb : ∀ x ∈ Icc a b, (F ⟨x, c⟩).im < 0) (ht : ∀ x ∈ Icc a b, 0 < (F ⟨x, d⟩).im) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, F ⟨x, y⟩ = 0 := by
  by_contra hcon
  push Not at hcon
  -- extend to the plane by clamping
  set P : ℂ → ℂ := fun z => ⟨max a (min b z.re), max c (min d z.im)⟩ with hP
  have hPc : Continuous P := by
    have h1 : Continuous fun z : ℂ => max a (min b z.re) :=
      continuous_const.max (continuous_const.min Complex.continuous_re)
    have h2 : Continuous fun z : ℂ => max c (min d z.im) :=
      continuous_const.max (continuous_const.min Complex.continuous_im)
    have h3 : P = fun z => ((max a (min b z.re) : ℝ) : ℂ) + ((max c (min d z.im) : ℝ) : ℂ) * Complex.I := by
      funext z; apply Complex.ext <;> simp [hP]
    rw [h3]
    exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  have hPm : ∀ z, (P z).re ∈ Icc a b ∧ (P z).im ∈ Icc c d := fun z =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hPid : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, P ⟨x, y⟩ = ⟨x, y⟩ := by
    intro x hx y hy
    apply Complex.ext
    · change max a (min b x) = x; rw [min_eq_right hx.2, max_eq_right hx.1]
    · change max c (min d y) = y; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hsc : IsSimplyConnected (univ : Set ℂ) := by
    have := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (univ : Set ℂ)
    infer_instance
  obtain ⟨G, hG, hGe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (hF.comp hPc).continuousOn (by
      rintro ⟨z, -, h⟩
      exact hcon _ (hPm z).1 _ (hPm z).2 h)
  have hGc : Continuous G := continuousOn_univ.1 hG
  have hE : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, Complex.exp (G ⟨x, y⟩) = F ⟨x, y⟩ := fun x hx y hy => by
    have := hGe (mem_univ (⟨x, y⟩ : ℂ))
    simp only [Function.comp_apply] at this
    rw [this, hPid x hx y hy]
  have hcx : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
    have h3 : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp
    rw [h3]; fun_prop
  -- along each side a branch of the logarithm is known
  have key : ∀ (γ : ℝ → ℂ) (u v : ℝ) (σ : ℂ), u ≤ v → Continuous γ → σ ^ 2 = 1 →
      (∀ t ∈ Icc u v, σ * F (γ t) ∈ Complex.slitPlane) →
      (∀ t ∈ Icc u v, Complex.exp (G (γ t)) = F (γ t)) →
      G (γ u) - Complex.log (σ * F (γ u)) = G (γ v) - Complex.log (σ * F (γ v)) := by
    intro γ u v σ huv hγ hσ hslit hexp
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    set g : ℝ → ℂ := fun t => G (γ t) - Complex.log (σ * F (γ t)) -
      (G (γ v) - Complex.log (σ * F (γ v))) with hg
    have hval : ∀ t ∈ Icc u v, Complex.exp (G (γ t) - Complex.log (σ * F (γ t))) = σ := by
      intro t ht
      have h0 := Complex.slitPlane_ne_zero (hslit t ht)
      rw [Complex.exp_sub, hexp t ht, Complex.exp_log h0]
      have hF0 : F (γ t) ≠ 0 := right_ne_zero_of_mul h0
      rw [div_eq_iff h0]
      linear_combination (-F (γ t)) * hσ
    have h1 := eq_of_exp_eq_one (isPreconnected_Icc : IsPreconnected (Icc u v)) (g := g)
      (((hGc.comp hγ).continuousOn.sub
        ((continuous_const.mul (hF.comp hγ)).continuousOn.clog hslit)).sub continuousOn_const)
      (fun t ht => by
        simp only [hg]
        rw [Complex.exp_sub, hval t ht, hval v (right_mem_Icc.2 huv), div_self hσ0])
      (left_mem_Icc.2 huv) (right_mem_Icc.2 huv)
    simp only [hg, sub_self] at h1
    exact sub_eq_zero.1 h1
  have ha' := left_mem_Icc.2 hab
  have hb' := right_mem_Icc.2 hab
  have hc' := left_mem_Icc.2 hcd
  have hd' := right_mem_Icc.2 hcd
  have kR := key (fun t => ⟨b, t⟩) c d 1 hcd (hcx.comp (by fun_prop : Continuous fun t : ℝ => (b, t)))
    (one_pow 2) (fun t ht => by rw [one_mul]; exact Or.inl (hr t ht)) (fun t ht => hE b hb' t ht)
  have kT := key (fun t => ⟨t, d⟩) a b 1 hab (hcx.comp (by fun_prop : Continuous fun t : ℝ => (t, d)))
    (one_pow 2) (fun t htt => by rw [one_mul]; exact Or.inr (ht t htt).ne') (fun t ht => hE t ht d hd')
  have kB := key (fun t => ⟨t, c⟩) a b 1 hab (hcx.comp (by fun_prop : Continuous fun t : ℝ => (t, c)))
    (one_pow 2) (fun t ht => by rw [one_mul]; exact Or.inr (hb t ht).ne) (fun t ht => hE t ht c hc')
  have kL := key (fun t => ⟨a, t⟩) c d (-1) hcd (hcx.comp (by fun_prop : Continuous fun t : ℝ => (a, t)))
    (by norm_num) (fun t ht => by
      rw [neg_one_mul]; refine Or.inl ?_; rw [Complex.neg_re]; linarith [hl t ht])
    (fun t ht => hE a ha' t ht)
  simp only [one_mul, neg_one_mul] at kR kT kB kL
  have e1 : Complex.log (F ⟨a, d⟩) - Complex.log (-F ⟨a, d⟩) = Real.pi * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · rw [Complex.sub_im, Complex.log_im, Complex.log_im,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos (ht a ha')]
      simp
  have e2 : Complex.log (F ⟨a, c⟩) - Complex.log (-F ⟨a, c⟩) = -(Real.pi * Complex.I) := by
    apply Complex.ext
    · simp [Complex.log_re]
    · rw [Complex.sub_im, Complex.log_im, Complex.log_im,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg (hb a ha')]
      simp
  have e3 : (2 : ℂ) * (Real.pi * Complex.I) = 0 := by
    linear_combination kB + kR - kT - kL - e1 + e2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this] at e3

/-- The logarithm of a ray at its landing point grows linearly. -/
theorem linear_bound {H : ℂ → ℂ} {β : ℂ} {ell : ℝ} (hell : 0 < ell)
    (hH : DifferentiableOn ℂ H strip)
    (hdr : ∀ ε > 0, ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a → u.im ∈ Icc (0 : ℝ) 1 → ‖H (u + ell) - H u - β‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ a ≤ a₀, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
      ‖H ((a - x : ℝ) : ℂ) + (x / ell : ℝ) * β‖ ≤ ε * (x / ell) + C := by
  obtain ⟨a₀, ha₀⟩ := hdr ε hε
  refine ⟨a₀, fun a ha => ?_⟩
  have hcont : Continuous fun t : ℝ => H t :=
    hH.continuousOn.comp_continuous Complex.continuous_ofReal ofReal_mem_strip
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := a - ell) (b := a)).exists_bound_of_continuousOn
    hcont.continuousOn
  have htel : ∀ (j : ℕ) (t : ℝ), t ≤ a → ‖H t - H ((t - j * ell : ℝ) : ℂ) - j * β‖ ≤ j * ε := by
    intro j
    induction j with
    | zero => intro t _; simp
    | succ j ih =>
      intro t ht
      have h1 := ih t ht
      have h2 := ha₀ ((t - (j + 1 : ℕ) * ell : ℝ) : ℂ) (by
        rw [Complex.ofReal_re]
        have : 0 ≤ ((j + 1 : ℕ) : ℝ) * ell := by positivity
        linarith) (by simp)
      rw [← Complex.ofReal_add, show t - (j + 1 : ℕ) * ell + ell = t - j * ell by push_cast; ring] at h2
      have e2 : H t - H ((t - (j + 1 : ℕ) * ell : ℝ) : ℂ) - ((j + 1 : ℕ) : ℂ) * β =
          (H t - H ((t - j * ell : ℝ) : ℂ) - j * β) +
            (H ((t - j * ell : ℝ) : ℂ) - H ((t - (j + 1 : ℕ) * ell : ℝ) : ℂ) - β) := by
        push_cast; ring
      rw [e2]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      push_cast; ring
  refine ⟨C₀ + ‖β‖, fun x hx => ?_⟩
  set j := ⌊x / ell⌋₊ with hj
  have h0 : 0 ≤ x / ell := by positivity
  have h1 : (j : ℝ) ≤ x / ell := Nat.floor_le h0
  have h2 : x / ell < j + 1 := Nat.lt_floor_add_one _
  have h3 : (j : ℝ) * ell ≤ x := by rwa [le_div_iff₀ hell] at h1
  have h4 : x < (j + 1) * ell := by rwa [div_lt_iff₀ hell] at h2
  have h5 := htel j (a - x + j * ell) (by linarith)
  rw [show a - x + j * ell - j * ell = a - x by ring] at h5
  have h6 := hC₀ (a - x + j * ell) ⟨by linarith, by linarith⟩
  have h7 : ‖((x / ell - j : ℝ) : ℂ) * β‖ ≤ ‖β‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have e1 : H ((a - x : ℝ) : ℂ) + (x / ell : ℝ) * β = H ((a - x + j * ell : ℝ) : ℂ) -
      (H ((a - x + j * ell : ℝ) : ℂ) - H ((a - x : ℝ) : ℂ) - j * β) + ((x / ell - j : ℝ) : ℂ) * β := by
    push_cast; ring
  rw [e1]
  have h8 := norm_add_le (H ((a - x + j * ell : ℝ) : ℂ) -
      (H ((a - x + j * ell : ℝ) : ℂ) - H ((a - x : ℝ) : ℂ) - j * β)) (((x / ell - j : ℝ) : ℂ) * β)
  have h9 := norm_sub_le (H ((a - x + j * ell : ℝ) : ℂ))
    (H ((a - x + j * ell : ℝ) : ℂ) - H ((a - x : ℝ) : ℂ) - j * β)
  have h10 : (j : ℝ) * ε ≤ ε * (x / ell) := by rw [mul_comm]; gcongr
  linarith

/-- Two different rays never meet. -/
theorem ray_ne {c e e' : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hee : e ≠ e')
    {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') : ray c e s ≠ ray c e' s' := by
  intro h
  have h1 := psi_injOn hc (one_lt_exp_mul he (ζ := s) (by simpa using hs))
    (one_lt_exp_mul he' (ζ := s') (by simpa using hs')) h
  have h2 : Real.exp s = Real.exp s' := by
    have := congrArg norm h1
    change ‖Complex.exp s * e‖ = ‖Complex.exp s' * e'‖ at this
    rw [norm_exp_mul he, norm_exp_mul he'] at this
    simpa using this
  rw [Real.exp_injective h2] at h1
  exact hee (mul_left_cancel₀ (Complex.exp_ne_zero _) h1)

/-- The difference of two linearly growing functions, up to a bounded error. -/
theorem meeting_approx {g g' : ℝ → ℂ} {a ell ε C₁ C₂ X b m : ℝ} {k N : ℕ} (hell : 0 < ell)
    (hε : 0 < ε) (hX : X = 2 * N) {β : ℂ}
    (hβ : β = (b : ℂ) + m * Complex.I + k * (2 * Real.pi * Complex.I))
    (hC₁ : ∀ x : ℝ, 0 ≤ x → ‖g (a - x) + (x / ell : ℝ) * β‖ ≤ ε * (x / ell) + C₁)
    (hC₂ : ∀ x : ℝ, 0 ≤ x → ‖g' (a - x) + (x / ell : ℝ) * ((b : ℂ) + m * Complex.I)‖ ≤
      ε * (x / ell) + C₂) {s v : ℝ} (hs1 : |s| ≤ X) (hv : v ∈ Icc 0 X) :
    ‖g (a - (2 * X - v) * ell) - g' (a - (2 * X - v + s) * ell) +
        ((3 * k * N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) -
        ((s * b : ℝ) + ((s * m + (v - X / 2) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I)‖ ≤
      5 * ε * X + (|C₁| + |C₂|) := by
  have hs2 := abs_le.1 hs1
  have p1 : 0 ≤ 2 * X - v := by linarith [hv.2]
  have p2 : 0 ≤ 2 * X - v + s := by linarith [hv.2, hs2.1]
  have q1 := hC₁ ((2 * X - v) * ell) (by positivity)
  have q2 := hC₂ ((2 * X - v + s) * ell) (by positivity)
  rw [mul_div_cancel_right₀ _ hell.ne'] at q1 q2
  have hXN : (X : ℂ) = 2 * N := by rw [hX]; push_cast; ring
  have e1 : g (a - (2 * X - v) * ell) - g' (a - (2 * X - v + s) * ell) +
        ((3 * k * N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) -
        ((s * b : ℝ) + ((s * m + (v - X / 2) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I) =
      (g (a - (2 * X - v) * ell) + ((2 * X - v : ℝ) : ℂ) * β) -
      (g' (a - (2 * X - v + s) * ell) + ((2 * X - v + s : ℝ) : ℂ) * ((b : ℂ) + m * Complex.I)) := by
    rw [hβ]
    push_cast
    rw [hXN]
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  have r1 : 2 * X - v ≤ 2 * X := by linarith [hv.1]
  have r2 : 2 * X - v + s ≤ 3 * X := by linarith [hv.1, hs2.2]
  have r3 : ε * (2 * X - v) ≤ ε * (2 * X) := by gcongr
  have r4 : ε * (2 * X - v + s) ≤ ε * (3 * X) := by gcongr
  linarith [le_abs_self C₁, le_abs_self C₂]

/-- **Two curves that turn at different rates meet**, up to a multiple of `2πi`. -/
theorem exists_meeting {g g' : ℝ → ℂ} (hg : Continuous g) (hg' : Continuous g')
    {a ell b m σ ε C₁ C₂ : ℝ} {k : ℕ} (hell : 0 < ell) (hb : 0 < b) (hk : 0 < k) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hσm : σ * |m| ≤ Real.pi / 4) (hε0 : 0 < ε) (hε1 : ε ≤ Real.pi / 40)
    (hε2 : ε ≤ b * σ / 20) {β : ℂ}
    (hβ : β = (b : ℂ) + m * Complex.I + k * (2 * Real.pi * Complex.I))
    (hC₁ : ∀ x : ℝ, 0 ≤ x → ‖g (a - x) + (x / ell : ℝ) * β‖ ≤ ε * (x / ell) + C₁)
    (hC₂ : ∀ x : ℝ, 0 ≤ x → ‖g' (a - x) + (x / ell : ℝ) * ((b : ℂ) + m * Complex.I)‖ ≤
      ε * (x / ell) + C₂) :
    ∃ (t t' : ℝ) (n : ℤ), g t = g' t' + n * (2 * Real.pi * Complex.I) := by
  have hpi := Real.pi_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max ((|C₁| + |C₂|) / (b * σ / 2)) (|C₁| + |C₂|)))
  have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN2 : (|C₁| + |C₂|) / (b * σ / 2) < N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hN3 : |C₁| + |C₂| < N := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  rw [div_lt_iff₀ (by positivity)] at hN2
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * N := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; linarith
  set E : ℝ := 5 * ε * X + (|C₁| + |C₂|) with hE
  set F : ℂ → ℂ := fun z => g (a - (2 * X - z.im) * ell) - g' (a - (2 * X - z.im + z.re) * ell) +
    ((3 * k * N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) with hF
  have hFc : Continuous F := by
    have k0 := Complex.continuous_im
    have k0' := Complex.continuous_re
    have k1 : Continuous fun z : ℂ => a - (2 * X - z.im) * ell := by fun_prop
    have k2 : Continuous fun z : ℂ => a - (2 * X - z.im + z.re) * ell := by fun_prop
    exact ((hg.comp k1).sub (hg'.comp k2)).add continuous_const
  have happrox : ∀ s v : ℝ, |s| ≤ σ * X → v ∈ Icc 0 X →
      ‖F ⟨s, v⟩ - ((s * b : ℝ) + ((s * m + (v - X / 2) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I)‖ ≤
        E := fun s v hs hv =>
    meeting_approx hell hε0 hX hβ hC₁ hC₂ (hs.trans (mul_le_of_le_one_left hX0.le hσ1)) hv
  have hre : ∀ s v : ℝ, |s| ≤ σ * X → v ∈ Icc 0 X → |(F ⟨s, v⟩).re - s * b| ≤ E :=
    fun s v hs hv => by
      have h0 := happrox s v hs hv
      generalize F ⟨s, v⟩ = w at h0 ⊢
      have := (Complex.abs_re_le_norm _).trans h0
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        mul_zero, add_zero] at this
      exact this
  have him : ∀ s v : ℝ, |s| ≤ σ * X → v ∈ Icc 0 X →
      |(F ⟨s, v⟩).im - (s * m + (v - X / 2) * (2 * Real.pi * k))| ≤ E := fun s v hs hv => by
    have h0 := happrox s v hs hv
    generalize F ⟨s, v⟩ = w at h0 ⊢
    have := (Complex.abs_im_le_norm _).trans h0
    rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add] at this
    exact this
  have hσX : 0 < σ * X := by positivity
  have E1 : E < σ * X * b := by
    have : 5 * ε * X ≤ b * σ / 4 * X := by nlinarith
    rw [hE]; nlinarith
  have E2 : σ * X * |m| + E < X / 2 * (2 * Real.pi * k) := by
    have t1 : 5 * ε * X ≤ Real.pi / 8 * X := by nlinarith
    have t2 : σ * X * |m| ≤ Real.pi / 4 * X := by nlinarith
    have t3 : Real.pi * X ≤ X / 2 * (2 * Real.pi * k) := by nlinarith [mul_pos hpi hX0]
    have t4 : |C₁| + |C₂| < Real.pi / 2 * X := by rw [hX]; nlinarith [Real.two_le_pi]
    have t5 := mul_pos hpi hX0
    rw [hE]; linarith
  have habs : ∀ s ∈ Icc (-(σ * X)) (σ * X), |s| ≤ σ * X := fun s hs => abs_le.2 hs
  have hsm : ∀ s ∈ Icc (-(σ * X)) (σ * X), |s * m| ≤ σ * X * |m| := fun s hs => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (habs s hs) (abs_nonneg m)
  obtain ⟨s, hs, v, hv, hz⟩ := exists_zero_of_sides hFc (a := -(σ * X)) (b := σ * X) (c := 0) (d := X)
    (by linarith) hX0.le
    (fun v hv => by
      have := (abs_le.1 (hre (-(σ * X)) v (habs _ ⟨le_rfl, by linarith⟩) hv)).2
      linarith)
    (fun v hv => by
      have := (abs_le.1 (hre (σ * X) v (habs _ ⟨by linarith, le_rfl⟩) hv)).1
      linarith)
    (fun s hs => by
      have h1 := (abs_le.1 (him s 0 (habs s hs) ⟨le_rfl, hX0.le⟩)).2
      have h2 := (abs_le.1 (hsm s hs)).2
      have h3 : (0 - X / 2) * (2 * Real.pi * k) = -(X / 2 * (2 * Real.pi * k)) := by ring
      linarith)
    (fun s hs => by
      have h1 := (abs_le.1 (him s X (habs s hs) ⟨hX0.le, le_rfl⟩)).1
      have h2 := (abs_le.1 (hsm s hs)).1
      have h3 : (X - X / 2) * (2 * Real.pi * k) = X / 2 * (2 * Real.pi * k) := by ring
      linarith)
  refine ⟨a - (2 * X - v) * ell, a - (2 * X - v + s) * ell, -(3 * k * N : ℕ), ?_⟩
  have hz1 : g (a - (2 * X - v) * ell) - g' (a - (2 * X - v + s) * ell) +
    ((3 * k * N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := hz
  push_cast at hz1 ⊢
  linear_combination hz1

/-- One of two rays at a repelling point cannot turn faster than the other. -/
theorem no_faster_turn {c y e e' β β' : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (hee : e ≠ e') {ell : ℝ} (hell : 0 < ell) (h : HasDrift c e ell y β)
    (h' : HasDrift c e' ell y β') (hb : 0 < β'.re) {k : ℕ} (hk : 0 < k)
    (hβ : β = β' + k * (2 * Real.pi * Complex.I)) : False := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', h2', h3'⟩ := h'
  have hpi := Real.pi_pos
  obtain ⟨σ, hσ0, hσ1, hσm⟩ : ∃ σ > 0, σ ≤ 1 ∧ σ * |β'.im| ≤ Real.pi / 4 := by
    refine ⟨min 1 (Real.pi / (4 * (|β'.im| + 1))), by positivity, min_le_left _ _, ?_⟩
    have h0 : min 1 (Real.pi / (4 * (|β'.im| + 1))) ≤ Real.pi / (4 * (|β'.im| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h0
    have h00 : 0 < min 1 (Real.pi / (4 * (|β'.im| + 1))) := by positivity
    nlinarith [abs_nonneg β'.im]
  have hε0 : 0 < min (Real.pi / 40) (β'.re * σ / 20) := by positivity
  obtain ⟨a₁, ha₁⟩ := linear_bound hell h1 h3 hε0
  obtain ⟨a₂, ha₂⟩ := linear_bound hell h1' h3' hε0
  obtain ⟨C₁, hC₁⟩ := ha₁ (min a₁ a₂) (min_le_left _ _)
  obtain ⟨C₂, hC₂⟩ := ha₂ (min a₁ a₂) (min_le_right _ _)
  obtain ⟨t, t', n, hn⟩ := exists_meeting (g := fun t : ℝ => H t) (g' := fun t : ℝ => H' t)
    (h1.continuousOn.comp_continuous Complex.continuous_ofReal ofReal_mem_strip)
    (h1'.continuousOn.comp_continuous Complex.continuous_ofReal ofReal_mem_strip)
    hell hb hk hσ0 hσ1 hσm hε0 (min_le_left _ _) (min_le_right _ _)
    (β := β) (by rw [hβ, Complex.re_add_im]) hC₁ (by rw [Complex.re_add_im]; exact hC₂)
  have hz2 : Complex.exp (H t) = Complex.exp (H' t') := Complex.exp_eq_exp_iff_exists_int.2 ⟨n, hn⟩
  rw [h2 _ (ofReal_mem_strip t), h2' _ (ofReal_mem_strip t'), exp_ofReal_ray, exp_ofReal_ray] at hz2
  exact ray_ne hc he he' hee (Real.exp_pos _) (Real.exp_pos _) (sub_left_inj.1 hz2)

/-- **All rays that land at one repelling point turn around it at the same rate.** -/
theorem drift_eq_of_common_point {c y e e' β β' : ℂ} (hc : c ∈ bounded) (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) {ell : ℝ} (hell : 0 < ell) (h : HasDrift c e ell y β)
    (h' : HasDrift c e' ell y β') (hb : 0 < β.re) (hexp : Complex.exp β = Complex.exp β') :
    β = β' := by
  by_cases hee : e = e'
  · subst hee; exact h.unique h'
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hre : β'.re = β.re := by rw [hk]; simp
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hk]; simp
    · exact (no_faster_turn hc he he' hee hell h h' (by rw [hre]; exact hb) hn
        (by rw [hk]; push_cast; ring)).elim
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hk]; simp
    · exact (no_faster_turn hc he' he (Ne.symm hee) hell h' h hb hn
        (by rw [hk]; push_cast; ring)).elim

/-- The drift over several periods. -/
theorem HasDrift.mul {c e y β : ℂ} {ell : ℝ} (hell : 0 ≤ ell) (h : HasDrift c e ell y β) {N : ℕ}
    (hN : 0 < N) : HasDrift c e (N * ell) y (N * β) := by
  obtain ⟨H, h1, h2, h3⟩ := h
  refine ⟨H, h1, h2, fun ε hε => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨a, ha⟩ := h3 (ε / N) (by positivity)
  have htel : ∀ j : ℕ, ∀ u : ℂ, u.re ≤ a - j * ell → u.im ∈ Icc (0 : ℝ) 1 →
      ‖H (u + (j * ell : ℝ)) - H u - j * β‖ ≤ j * (ε / N) := by
    intro j
    induction j with
    | zero => intro u _ _; simp
    | succ j ih =>
      intro u hu hv
      push_cast at hu
      have k1 := ih u (by linarith) hv
      have k2 := ha (u + (j * ell : ℝ)) (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
        (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv)
      have e1 : u + (((j + 1 : ℕ) : ℝ) * ell : ℝ) = u + (j * ell : ℝ) + ell := by push_cast; ring
      have e2 : H (u + (((j + 1 : ℕ) : ℝ) * ell : ℝ)) - H u - ((j + 1 : ℕ) : ℂ) * β =
          (H (u + (j * ell : ℝ)) - H u - j * β) +
          (H (u + (j * ell : ℝ) + ell) - H (u + (j * ell : ℝ)) - β) := by
        rw [e1]; push_cast; ring
      rw [e2]
      refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
      push_cast; ring
  refine ⟨a - N * ell, fun u hu hv => (htel N u hu hv).trans (le_of_eq ?_)⟩
  field_simp

/-- The rate of turning per step of `f_c^P` does not depend on the ray. -/
theorem rate_unique {c y e e' β β' : ℂ} (hc : c ∈ bounded) {P q q' : ℕ} (hP : 0 < P) (hq : 0 < q)
    (hq' : 0 < q') (hfix : orbit c P y = y) (hl : 1 < ‖deriv (orbit c P) y‖) (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (hper : e ^ 2 ^ (P * q) = e) (hper' : e' ^ 2 ^ (P * q') = e')
    (hy : Lands c e y) (hy' : Lands c e' y)
    (hβ : HasDrift c e ((P * q : ℕ) * Real.log 2) y β)
    (hβ' : HasDrift c e' ((P * q' : ℕ) * Real.log 2) y β') : β / q = β' / q' := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : ∀ {e β : ℂ} {q : ℕ}, ‖e‖ = 1 → e ^ 2 ^ (P * q) = e → Lands c e y →
      HasDrift c e ((P * q : ℕ) * Real.log 2) y β → Complex.exp β = deriv (orbit c P) y ^ q := by
    intro e β q he hper hy hβ
    obtain ⟨β₁, h1, h2⟩ := exists_drift hc he hper hy
    rw [hβ.unique h1, h2, deriv_orbit_mul_of_fixed hfix]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have k1 := HasDrift.mul (by positivity) hβ hq'
  have k2 := HasDrift.mul (by positivity) hβ' hq
  have e1 : (q : ℝ) * ((P * q' : ℕ) * Real.log 2) = q' * ((P * q : ℕ) * Real.log 2) := by
    push_cast; ring
  rw [e1] at k2
  have x1 := hexp he hper hy hβ
  have x2 := hexp he' hper' hy' hβ'
  have hre : 0 < ((q' : ℂ) * β).re := by
    have h1 : 0 < β.re := by
      have h2 := congrArg norm x1
      rw [Complex.norm_exp, norm_pow] at h2
      have h3 := one_lt_pow₀ hl hq.ne'
      rw [← h2] at h3
      exact Real.one_lt_exp_iff.1 h3
    have : ((q' : ℂ) * β).re = q' * β.re := by simp
    rw [this]; positivity
  have h3 := drift_eq_of_common_point hc he he' (by positivity) k1 k2 hre (by
    rw [Complex.exp_nat_mul, Complex.exp_nat_mul, x1, x2, ← pow_mul, ← pow_mul, mul_comm])
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqc' : (q' : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
  rw [div_eq_div_iff hqc hqc']
  linear_combination h3

section Bumping

variable {X : Type*} [TopologicalSpace X]

/-- **Boundary bumping.**  In a compact connected Hausdorff space every point of an open set that
is not everything is joined to the boundary by a connected set in the closure. -/
theorem exists_connected_to_boundary [T2Space X] [CompactSpace X] [PreconnectedSpace X] {O : Set X}
    (hO : IsOpen O) (hne : O ≠ univ) {x : X} (hx : x ∈ O) :
    ∃ K ⊆ closure O, IsPreconnected K ∧ x ∈ K ∧ ∃ b ∈ K, b ∉ O := by
  haveI : CompactSpace (closure O) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  set x' : closure O := ⟨x, subset_closure hx⟩ with hx'
  refine ⟨Subtype.val '' connectedComponent x', by rintro _ ⟨y, -, rfl⟩; exact y.2,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨x', mem_connectedComponent, rfl⟩, ?_⟩
  by_contra hcon
  push Not at hcon
  set B : Set (closure O) := {b | (b : X) ∉ O} with hB
  have hBc : IsCompact B := ((hO.preimage continuous_subtype_val).isClosed_compl).isCompact
  have h1 : ∀ b ∈ B, ∃ Q : Set (closure O), IsClopen Q ∧ x' ∈ Q ∧ b ∉ Q := by
    intro b hb
    have h2 : b ∉ connectedComponent x' := fun h => hb (hcon _ ⟨b, h, rfl⟩)
    rw [connectedComponent_eq_iInter_isClopen] at h2
    simp only [mem_iInter, not_forall] at h2
    obtain ⟨⟨Q, hQ, hz⟩, hb'⟩ := h2
    exact ⟨Q, hQ, hz, hb'⟩
  choose! Q hQ hxQ hbQ using h1
  obtain ⟨t, ht⟩ := hBc.elim_nhds_subcover' (fun b hb => (Q b)ᶜ)
    fun b hb => (hQ b hb).isClosed.isOpen_compl.mem_nhds (hbQ b hb)
  set P : Set (closure O) := ⋂ b ∈ t, Q b with hP
  have hPc : IsClopen P := t.finite_toSet.isClopen_biInter fun b _ => hQ b b.2
  have hxP : x' ∈ P := mem_iInter₂.2 fun b _ => hxQ b b.2
  have hPO : ∀ b ∈ P, (b : X) ∈ O := by
    intro b hb
    by_contra hbO
    obtain ⟨b', hb't, hb'⟩ := mem_iUnion₂.1 (ht hbO)
    exact hb' (mem_iInter₂.1 hb b' hb't)
  -- so `P` is clopen in the whole space
  have hcl : IsClosed (Subtype.val '' P) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hPc.isClosed
  have hop : IsOpen (Subtype.val '' P) := by
    obtain ⟨W, hW, hWP⟩ := isOpen_induced_iff.1 hPc.isOpen
    have : Subtype.val '' P = W ∩ O := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by rw [← hWP] at hb; exact hb, hPO b hb⟩
      · rintro ⟨hy, hyO⟩
        exact ⟨⟨y, subset_closure hyO⟩, by rw [← hWP]; exact hy, rfl⟩
    rw [this]; exact hW.inter hO
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨x, x', hxP, rfl⟩
  refine hne (eq_univ_of_forall fun y => ?_)
  have : y ∈ Subtype.val '' P := by rw [huniv]; trivial
  obtain ⟨b, hb, rfl⟩ := this
  exact hPO b hb

end Bumping

/-- Near a point where a holomorphic function has modulus one, the part where its modulus is at
most one is connected in suitable small neighborhoods. -/
theorem exists_connected_side {f : ℂ → ℂ} {c₀ : ℂ} (hf : AnalyticAt ℂ f c₀) (h1 : ‖f c₀‖ = 1)
    (hnc : ¬∀ᶠ c in 𝓝 c₀, f c = f c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set ℂ, IsOpen V ∧ c₀ ∈ V ∧ V ⊆ Metric.ball c₀ ε ∧
      IsPreconnected {c | c ∈ V ∧ ‖f c‖ ≤ 1} ∧
      {c | c ∈ V ∧ ‖f c‖ ≤ 1} ⊆ closure {c | c ∈ V ∧ ‖f c‖ < 1} := by
  set μ := f c₀ with hμ
  have hfa : AnalyticAt ℂ (fun c => f c - μ) c₀ := hf.sub analyticAt_const
  obtain ⟨l, g, hg, hg0, hfg⟩ := hfa.exists_eventuallyEq_pow_smul_nonzero_iff.2
    (fun h => hnc (h.mono fun c hc => sub_eq_zero.1 hc))
  have hl : l ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp only [pow_zero, one_smul, hμ, sub_self] at this
    exact hg0 this.symm
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (g c₀) (Nat.pos_of_ne_zero hl)
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow hl] at hα; exact hg0 hα.symm
  set h : ℂ → ℂ := fun c => α * Complex.exp (Complex.log (g c / g c₀) / l) with hh
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hquot : AnalyticAt ℂ (fun c => g c / g c₀) c₀ := hg.div analyticAt_const hg0
  have hha : AnalyticAt ℂ h c₀ := by
    refine analyticAt_const.mul (AnalyticAt.cexp ((hquot.clog ?_).div analyticAt_const hlc))
    rw [div_self hg0]; exact Complex.one_mem_slitPlane
  have hhpow : ∀ᶠ c in 𝓝 c₀, h c ^ l = g c := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with c hc
    simp only [hh]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hlc, Complex.exp_log (div_ne_zero hc hg0),
      hα, mul_div_cancel₀ _ hg0]
  set φ : ℂ → ℂ := fun c => (c - c₀) * h c with hφ
  have hφa : AnalyticAt ℂ φ c₀ := (analyticAt_id.sub analyticAt_const).mul hha
  have hh0 : h c₀ = α := by simp only [hh]; rw [div_self hg0]; simp
  have hφd : HasStrictDerivAt φ α c₀ := by
    have k1 := hφa.hasStrictDerivAt
    have k2 : HasDerivAt φ (1 * h c₀ + (c₀ - c₀) * deriv h c₀) c₀ :=
      ((hasDerivAt_id c₀).sub_const c₀).mul hha.differentiableAt.hasDerivAt
    rw [sub_self, zero_mul, one_mul, add_zero, hh0] at k2
    rwa [k2.deriv] at k1
  set Φ := (hφd.hasStrictFDerivAt_equiv hα0).toOpenPartialHomeomorph φ with hΦ
  have hΦc : ∀ z, Φ z = φ z := fun z => rfl
  have hsrc : c₀ ∈ Φ.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hφ0 : φ c₀ = 0 := by simp [hφ]
  have htgt : (0 : ℂ) ∈ Φ.target := by
    have := Φ.map_source hsrc
    rwa [hΦc, hφ0] at this
  have hψ0 : Φ.symm 0 = c₀ := by
    have := Φ.left_inv hsrc
    rwa [hΦc, hφ0] at this
  have hev : ∀ᶠ c in 𝓝 c₀, f c = μ + φ c ^ l ∧ c ∈ Metric.ball c₀ ε := by
    filter_upwards [hfg, hhpow, Metric.ball_mem_nhds c₀ hε] with c k1 k2 k3
    refine ⟨?_, k3⟩
    simp only [hφ]
    rw [mul_pow, k2, ← smul_eq_mul, ← k1]; ring
  have hψc : ContinuousAt Φ.symm 0 := Φ.continuousAt_symm htgt
  have hev' : ∀ᶠ w in 𝓝 (0 : ℂ), f (Φ.symm w) = μ + φ (Φ.symm w) ^ l ∧
      Φ.symm w ∈ Metric.ball c₀ ε := by
    have := hψc.tendsto
    rw [hψ0] at this
    exact this.eventually hev
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Φ.open_target.mem_nhds htgt) hev')
  have hsv : ∀ w ∈ Metric.ball (0 : ℂ) s, w ∈ Φ.target ∧ f (Φ.symm w) = μ + w ^ l ∧
      Φ.symm w ∈ Metric.ball c₀ ε := fun w hw => by
    obtain ⟨k1, k2, k3⟩ := hs' hw
    refine ⟨k1, ?_, k3⟩
    rw [k2]
    have := Φ.right_inv k1
    rw [hΦc] at this
    rw [this]
  set V : Set ℂ := Φ.symm '' Metric.ball 0 s with hV
  have hVo : IsOpen V := Φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun w hw => (hsv w hw).1
  set S : Set ℂ := {w | w ∈ Metric.ball (0 : ℂ) s ∧ ‖μ + w ^ l‖ ≤ 1} with hS
  have hside : ∀ p : ℝ → Prop, {c | c ∈ V ∧ p ‖f c‖} =
      Φ.symm '' {w | w ∈ Metric.ball (0 : ℂ) s ∧ p ‖μ + w ^ l‖} := by
    intro p
    ext c
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hp⟩
      exact ⟨w, ⟨hw, by rwa [← (hsv w hw).2.1]⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hp⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, by rwa [(hsv w hw).2.1]⟩
  have hψon : ContinuousOn Φ.symm (Metric.ball 0 s) :=
    Φ.continuousOn_symm.mono fun w hw => (hsv w hw).1
  have hcomb : ∀ (w : ℂ) (t : ℝ), μ + ((t : ℂ) * w) ^ l =
      ((1 - t ^ l : ℝ) : ℂ) * μ + ((t ^ l : ℝ) : ℂ) * (μ + w ^ l) := fun w t => by
    push_cast; ring
  have hball : ∀ (w : ℂ) (t : ℝ), w ∈ Metric.ball (0 : ℂ) s → 0 ≤ t → t ≤ 1 →
      (t : ℂ) * w ∈ Metric.ball (0 : ℂ) s := fun w t hw h0 h1 => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hw
  refine ⟨V, hVo, ⟨0, Metric.mem_ball_self hs, hψ0⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (hsv w hw).2.2
  · rw [hside (fun x => x ≤ 1)]
    refine IsPreconnected.image ?_ _ (hψon.mono fun w hw => hw.1)
    have h0S : (0 : ℂ) ∈ {w | w ∈ Metric.ball (0 : ℂ) s ∧ ‖μ + w ^ l‖ ≤ 1} :=
      ⟨Metric.mem_ball_self hs, by rw [zero_pow hl, add_zero, h1]⟩
    have hstar : ∀ ⦃w : ℂ⦄, w ∈ {w | w ∈ Metric.ball (0 : ℂ) s ∧ ‖μ + w ^ l‖ ≤ 1} → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        t • w ∈ {w | w ∈ Metric.ball (0 : ℂ) s ∧ ‖μ + w ^ l‖ ≤ 1} := by
      rintro w ⟨hw, hw1⟩ t ht0 ht1
      rw [Complex.real_smul]
      refine ⟨hball w t hw ht0 ht1, ?_⟩
      rw [hcomb]
      have h2 : t ^ l ≤ 1 := pow_le_one₀ ht0 ht1
      have h3 : 0 ≤ t ^ l := by positivity
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg h3, h1]
      nlinarith
    have hst : StarConvex ℝ (0 : ℂ) {w | w ∈ Metric.ball (0 : ℂ) s ∧ ‖μ + w ^ l‖ ≤ 1} := by
      rw [starConvex_zero_iff]
      exact hstar
    exact (hst.isPathConnected h0S).isConnected.isPreconnected
  · rw [hside (fun x => x ≤ 1), hside (fun x => x < 1)]
    rintro _ ⟨w, ⟨hw, hw1⟩, rfl⟩
    have hcw : ContinuousWithinAt Φ.symm {w | w ∈ Metric.ball (0 : ℂ) s ∧ ‖μ + w ^ l‖ < 1} w :=
      (hψon w hw).mono fun v hv => hv.1
    refine hcw.mem_closure_image ?_
    by_cases hw0 : w = 0
    · subst hw0
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set τ : ℝ := min (1 / 2) ((min δ s / 2) ^ l) with hτ
      have hτ0 : 0 < τ := by positivity
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(τ : ℂ) * μ) (Nat.pos_of_ne_zero hl)
      have hvn : ‖v‖ ≤ min δ s / 2 := by
        have h2 : ‖v‖ ^ l = τ := by
          rw [← norm_pow, hv, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ0.le, h1,
            mul_one]
        refine le_of_pow_le_pow_left₀ hl (by positivity) ?_
        rw [h2]; exact min_le_right _ _
      have h3 : 0 < min δ s := lt_min hδ hs
      refine ⟨v, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]; linarith [min_le_right δ s]
      · rw [hv, show μ + -(τ : ℂ) * μ = ((1 - τ : ℝ) : ℂ) * μ by push_cast; ring, norm_mul, h1, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith [min_le_left (1 / 2 : ℝ) ((min δ s / 2) ^ l)])]
        linarith
      · rw [dist_comm, dist_zero_right]; linarith [min_le_left δ s]
    · have hlim : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
        have h2 : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
        have h3 := h2.tendsto 1
        rw [Complex.ofReal_one, one_mul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      refine ⟨hball w t hw ht.1.le ht.2.le, ?_⟩
      have h2 : 0 < t ^ l := pow_pos ht.1 l
      have h3 : t ^ l < 1 := pow_lt_one₀ ht.1.le ht.2 hl
      have h4 := (strictConvex_closedBall ℝ (0 : ℂ) 1) (x := μ) (y := μ + w ^ l)
        (mem_closedBall_zero_iff.2 h1.le) (mem_closedBall_zero_iff.2 hw1)
        (fun h => pow_ne_zero l hw0 (by simpa using h)) (a := 1 - t ^ l) (b := t ^ l)
        (by linarith) h2 (by ring)
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, Complex.real_smul, Complex.real_smul,
        ← hcomb] at h4
      exact h4

/-- Some ray lands at `y`, with exact period `q` under `f_c^P`, and the multiplier of `y` under
`f_c^P` is attached to `ω` by that ray. -/
def Rooted (P q : ℕ) (c y ω : ℂ) : Prop :=
  ∃ e β, 0 < q ∧ ‖e‖ = 1 ∧ e ^ 2 ^ (P * q) = e ∧ (∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e) ∧
    Lands c e y ∧ HasDrift c e ((P * q : ℕ) * Real.log 2) y β ∧
    deriv (orbit c P) y / Complex.exp (β / q) = ω

/-- Every repelling point is attached to some number. -/
theorem exists_rooted {c y : ℂ} (hc : c ∈ bounded) {P : ℕ} (hP : 0 < P) (hfix : orbit c P y = y)
    (hl : 1 < ‖deriv (orbit c P) y‖) : ∃ q ω, Rooted P q c y ω := by
  classical
  obtain ⟨e, k, hk, he, hper, hy⟩ := lands_of_repelling hc hP hfix hl
  have hex : ∃ q, 0 < q ∧ e ^ 2 ^ (P * q) = e := ⟨k, hk, hper⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  obtain ⟨β, hβ, -⟩ := exists_drift hc he h2 hy
  exact ⟨Nat.find hex, _, e, β, h1, he, h2, fun i hi hiq h => Nat.find_min hex hiq ⟨hi, h⟩, hy, hβ,
    rfl⟩

/-- The number does not depend on the ray. -/
theorem Rooted.unique {P q q' : ℕ} {c y ω ω' : ℂ} (hc : c ∈ bounded) (hP : 0 < P)
    (hfix : orbit c P y = y) (hl : 1 < ‖deriv (orbit c P) y‖) (h : Rooted P q c y ω)
    (h' : Rooted P q' c y ω') : ω = ω' := by
  obtain ⟨e, β, hq, he, hper, -, hy, hβ, rfl⟩ := h
  obtain ⟨e', β', hq', he', hper', -, hy', hβ', rfl⟩ := h'
  rw [rate_unique hc hP hq hq' hfix hl he he' hper hper' hy hy' hβ hβ']

/-- The number is a root of unity, and the multiplier is close to it when the period is large. -/
theorem Rooted.near {P q : ℕ} {c y ω : ℂ} (hc : c ∈ bounded) (hP : 0 < P)
    (hfix : orbit c P y = y) (h : Rooted P q c y ω) :
    0 < q ∧ ω ^ q = 1 ∧ (6 * P ≤ q → ‖deriv (orbit c P) y - ω‖ ≤ 12 * P / q) := by
  obtain ⟨e, β, hq, he, hper, hmin, hy, hβ, rfl⟩ := h
  exact ⟨hq, multiplier_near_satellite_root hc hP hq hfix he hper hmin hy hβ⟩

/-- The multiplier is also close to the number when its modulus is close to one. -/
theorem Rooted.near_circle {P q : ℕ} {c y ω : ℂ} (hc : c ∈ bounded) (hP : 0 < P)
    (hfix : orbit c P y = y) (hl : 1 < ‖deriv (orbit c P) y‖) (h : Rooted P q c y ω) :
    ∃ r : ℂ, deriv (orbit c P) y = ω * Complex.exp r ∧
      ‖r‖ ^ 2 ≤ 2 * Real.pi * P * Real.log 2 * Real.log ‖deriv (orbit c P) y‖ := by
  obtain ⟨e, β, hq, he, hper, hmin, hy, hβ, rfl⟩ := h
  refine ⟨β / q, by rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _)], ?_⟩
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hPq : 0 < P * q := Nat.mul_pos hP hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell : 0 < (P * q : ℕ) * Real.log 2 := mul_pos (by exact_mod_cast hPq) hlog
  have hlq : deriv (orbit c (P * q)) y = deriv (orbit c P) y ^ q := deriv_orbit_mul_of_fixed hfix q
  have hne : deriv (orbit c (P * q)) y ≠ 0 := by
    rw [hlq]; exact pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans hl))
  obtain ⟨i, β', h0, h1, h2⟩ := multiplier_inequality hc hPq
    (e := fun i : Fin q => e ^ 2 ^ (P * (i : ℕ)))
    (fun i => by rw [norm_pow, he, one_pow]) (directions_injective_mul hper hmin)
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, hper])
    (fun i => by
      have := hy.iterate hc he (P * (i : ℕ))
      rwa [orbit_mul_of_fixed hfix] at this)
  rw [Fintype.card_fin] at h2
  have h3 := hβ.along hell hc he hy (P * (i : ℕ)) fun j hj =>
    orbit_ne_zero_of_deriv hne j (hj.trans (Nat.mul_lt_mul_of_pos_left i.2 hP))
  rw [orbit_mul_of_fixed hfix] at h3
  obtain rfl := h0.unique h3
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hre : β'.re = q * Real.log ‖deriv (orbit c P) y‖ := by
    have h4 := congrArg (fun z => Real.log ‖z‖) h1
    simp only [Complex.norm_exp, Real.log_exp] at h4
    rw [h4, hlq, norm_pow, Real.log_pow]
  rw [norm_div, Complex.norm_natCast, div_pow, div_le_iff₀ (by positivity)]
  rw [hre] at h2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h5 : ‖β'‖ ^ 2 ≤ 2 * Real.pi * P * Real.log 2 * Real.log ‖deriv (orbit c P) y‖ * q := by
    refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hq0
    push_cast; ring
  have h6 : 0 ≤ 2 * Real.pi * P * Real.log 2 * Real.log ‖deriv (orbit c P) y‖ := by
    have := Real.log_pos hl
    have := Real.pi_pos
    positivity
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ h6)
  nlinarith

/-- The number stays the same along a continuous branch of the fixed point. -/
theorem Rooted.eventually {P q : ℕ} {c₀ ω : ℂ} {ζ : ℂ → ℂ} (hc₀ : c₀ ∈ bounded) (hP : 0 < P)
    (hfix₀ : orbit c₀ P (ζ c₀) = ζ c₀) (hl : 1 < ‖deriv (orbit c₀ P) (ζ c₀)‖)
    (hζ : ContinuousAt ζ c₀) (hfix : ∀ᶠ c in 𝓝[bounded] c₀, orbit c P (ζ c) = ζ c)
    (h : Rooted P q c₀ (ζ c₀) ω) : ∀ᶠ c in 𝓝[bounded] c₀, Rooted P q c (ζ c) ω := by
  obtain ⟨e, β₀, hq, he, hper, hmin, hy₀, hβ₀, hω⟩ := h
  have hn : 0 < P * q := Nat.mul_pos hP hq
  have hl' : 1 < ‖deriv (orbit c₀ (P * q)) (ζ c₀)‖ := by
    rw [deriv_orbit_mul_of_fixed hfix₀, norm_pow]; exact one_lt_pow₀ hl hq.ne'
  obtain ⟨κ, hκ, r, hr, hexp⟩ := expands hl
  have h1 := attached_stable hP hq he hper hmin hc₀ hy₀ hfix₀ hl hβ₀
  have h2 := landing_stable hc₀ he hn hper hy₀ hl' hr
  have h3 : ∀ᶠ c in 𝓝[bounded] c₀, ‖ζ c - ζ c₀‖ < r := by
    have := hζ.eventually (Metric.ball_mem_nhds (ζ c₀) hr)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with c hc
    rwa [dist_eq_norm] at hc
  have h4 : ∀ᶠ c in 𝓝[bounded] c₀, ‖c - c₀‖ < r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c₀ hr)] with c hc
    rwa [Metric.mem_ball, dist_eq_norm] at hc
  filter_upwards [h1, h2, h3, h4, hfix, self_mem_nhdsWithin] with c k1 ⟨y, k2, hy⟩ k3 k4 k5 hc
  obtain ⟨β, hβ, -⟩ := exists_drift hc he hper hy
  obtain ⟨m1, m2, m3⟩ := k1 y β hy hβ
  have hyζ : y = ζ c := by
    have h5 := hexp c y (ζ c) k4 k2 k3
    rw [m1, k5] at h5
    have h6 : ‖y - ζ c‖ = 0 := by nlinarith [norm_nonneg (y - ζ c)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  subst hyζ
  exact ⟨e, β, hq, he, hper, hmin, hy, hβ, m3.trans hω⟩

/-- The number is the same all along a connected set of parameters. -/
theorem rooted_constant {P : ℕ} (hP : 0 < P) {ζ : ℂ → ℂ} {S : Set ℂ} (hS : IsPreconnected S)
    (hSb : S ⊆ bounded) (hζ : ∀ c ∈ S, ContinuousAt ζ c) (hfix : ∀ c ∈ S, orbit c P (ζ c) = ζ c)
    (hfix' : ∀ c ∈ S, ∀ᶠ x in 𝓝 c, orbit x P (ζ x) = ζ x)
    (hl : ∀ c ∈ S, 1 < ‖deriv (orbit c P) (ζ c)‖) {c₁ ω : ℂ} (hc₁ : c₁ ∈ S) {q₁ : ℕ}
    (h₁ : Rooted P q₁ c₁ (ζ c₁) ω) {c : ℂ} (hc : c ∈ S) : ∃ q, Rooted P q c (ζ c) ω := by
  have key : ∀ x ∈ S, ∀ q ω', Rooted P q x (ζ x) ω' → ∀ᶠ y in 𝓝[S] x, Rooted P q y (ζ y) ω' :=
    fun x hx q ω' h => (h.eventually (hSb hx) hP (hfix x hx) (hl x hx) (hζ x hx)
      ((hfix' x hx).filter_mono nhdsWithin_le_nhds)).filter_mono (nhdsWithin_mono _ hSb)
  by_contra hcon
  have hU : ∀ x ∈ S, (∃ q, Rooted P q x (ζ x) ω) → {y | ∃ q, Rooted P q y (ζ y) ω} ∈ 𝓝[S] x :=
    fun x hx ⟨q, h⟩ => (key x hx q ω h).mono fun y hy => ⟨q, hy⟩
  have hV : ∀ x ∈ S, (¬∃ q, Rooted P q x (ζ x) ω) →
      {y | y ∈ S → ¬∃ q, Rooted P q y (ζ y) ω} ∈ 𝓝[S] x := by
    intro x hx h
    obtain ⟨q, ω', h'⟩ := exists_rooted (hSb hx) hP (hfix x hx) (hl x hx)
    filter_upwards [key x hx q ω' h'] with y hy hyS ⟨q', hy'⟩
    obtain rfl := hy'.unique (hSb hyS) hP (hfix y hyS) (hl y hyS) hy
    exact h ⟨q, h'⟩
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hclopen : IsClopen {x : S | ∃ q, Rooted P q x (ζ x) ω} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      have := hV x x.2 hx
      rw [nhdsWithin_eq_map_subtype_coe x.2, mem_map] at this
      filter_upwards [this] with y hy using hy y.2
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      have := hU x x.2 hx
      rwa [nhdsWithin_eq_map_subtype_coe x.2, mem_map] at this
  have huniv := hclopen.eq_univ ⟨⟨c₁, hc₁⟩, q₁, h₁⟩
  have : (⟨c, hc⟩ : S) ∈ {x : S | ∃ q, Rooted P q x (ζ x) ω} := by rw [huniv]; trivial
  exact hcon this

/-- The analytic motion of a periodic point and of its multiplier. -/
theorem exists_analytic_motion {n : ℕ} {c₀ z₀ : ℂ} (hfix : orbit c₀ n z₀ = z₀)
    (hd : deriv (orbit c₀ n) z₀ ≠ 1) :
    ∃ ζ : ℂ → ℂ, ζ c₀ = z₀ ∧ AnalyticAt ℂ ζ c₀ ∧ (∀ᶠ c in 𝓝 c₀, orbit c n (ζ c) = ζ c) ∧
      AnalyticAt ℂ (fun c => deriv (orbit c n) (ζ c)) c₀ := by
  have e1 : ∀ c z n, LoopsQuadraticTransversality.returnOrbit c z n = orbit c n z := by
    intro c z n
    induction n with
    | zero => rfl
    | succ n ih => change _ ^ 2 + c = orbit c n z ^ 2 + c; rw [ih]
  have e2 : ∀ c z n, LoopsQuadraticTransversality.returnMultiplier c z n = deriv (orbit c n) z := by
    intro c z n
    induction n with
    | zero => exact (hasDerivAt_id z).deriv.symm
    | succ n ih =>
      change 2 * LoopsQuadraticTransversality.returnOrbit c z n * _ = _
      rw [ih, e1, deriv_orbit_succ]
  obtain ⟨ζ, h1, h2, h3, -, -⟩ := LoopsQuadraticTransversality.periodic_point_motion c₀ z₀ n
    (by rw [e1]; exact hfix) (by rw [e2]; exact hd)
  refine ⟨ζ, h1, h2, ?_, ?_⟩
  · filter_upwards [h3] with c hc
    rw [e1] at hc; exact hc
  · have horb : ∀ m, AnalyticAt ℂ (fun c => orbit c m (ζ c)) c₀ := by
      intro m
      induction m with
      | zero => exact h2
      | succ m ih => exact (ih.pow 2).add analyticAt_id
    have : ∀ m, AnalyticAt ℂ (fun c => deriv (orbit c m) (ζ c)) c₀ := by
      intro m
      induction m with
      | zero =>
        have : (fun c => deriv (orbit c 0) (ζ c)) = fun _ => 1 := by
          funext c; exact (hasDerivAt_id (ζ c)).deriv
        rw [this]; exact analyticAt_const
      | succ m ih =>
        have : (fun c => deriv (orbit c (m + 1)) (ζ c)) =
            fun c => 2 * orbit c m (ζ c) * deriv (orbit c m) (ζ c) := by
          funext c; exact deriv_orbit_succ c (ζ c) m
        rw [this]; exact (analyticAt_const.mul (horb m)).mul ih
    exact this n

/-- The multiplier is not constant near a parameter where its modulus is one. -/
theorem multiplier_not_constant {P : ℕ} (hP : 0 < P) {c₀ μ : ℂ} (hμ : ‖μ‖ = 1) {ζ : ℂ → ℂ}
    (hfix : ∀ᶠ c in 𝓝 c₀, orbit c P (ζ c) = ζ c) :
    ¬∀ᶠ c in 𝓝 c₀, deriv (orbit c P) (ζ c) = μ := by
  intro h
  have h1 : ∀ᶠ c in 𝓝 c₀, (multiplierPoly P μ).eval c = 0 := by
    filter_upwards [h, hfix] with c k1 k2
    obtain ⟨m, -, k3, k4⟩ := eval_multiplierPoly hP μ c
    rw [k4]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ζ c, (k3 _).2 k2, by rw [k1, sub_self]⟩)
  have h2 : multiplierPoly P μ = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    exact infinite_of_mem_nhds c₀ h1
  have h3 := one_le_eval_multiplierPoly_zero hP hμ
  rw [h2, Polynomial.eval_zero, norm_zero] at h3
  exact absurd h3 (by norm_num)

/-- A fixed point near `c₀` whose multiplier has modulus above one: all data in one place. -/
structure Branch (P : ℕ) (c₀ : ℂ) (ζ : ℂ → ℂ) (r : ℝ) : Prop where
  cont : ∀ c ∈ Metric.ball c₀ r, ContinuousAt ζ c
  fixed : ∀ c ∈ Metric.ball c₀ r, orbit c P (ζ c) = ζ c
  mult : ∀ c ∈ Metric.ball c₀ r, ContinuousAt (fun x => deriv (orbit x P) (ζ x)) c

/-- **The part of the Mandelbrot set where the point is repelling comes in small pieces** near a
parameter where the multiplier has modulus one and is not a root of unity. -/
theorem exists_small_pieces {P : ℕ} (hP : 0 < P) {c₀ μ : ℂ} (hμ : ‖μ‖ = 1)
    (hroot : ∀ k, 0 < k → μ ^ k ≠ 1) {ζ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hζ : Branch P c₀ ζ r)
    (hμ' : deriv (orbit c₀ P) (ζ c₀) = μ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ S : Set ℂ, IsPreconnected S → S ⊆ bounded → S ⊆ Metric.ball c₀ r →
      (∀ c ∈ S, 1 < ‖deriv (orbit c P) (ζ c)‖) → ∀ c₁ ∈ S, ‖c₁ - c₀‖ < ρ →
        ∀ c ∈ S, ‖c - c₁‖ ≤ η := by
  set D : ℕ := P * 2 ^ (P - 1) with hD
  have hD0 : 0 < D := by positivity
  have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
  set h : ℝ := min 1 (η / (2 * D)) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhη : 2 * h * D ≤ η := by
    have : h ≤ η / (2 * D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max (6 * P : ℝ) (12 * P * (180 / h) ^ D))
  have hQ1 : (6 * P : ℝ) < Q := (le_max_left _ _).trans_lt hQ
  have hQ2 : 12 * P * (180 / h) ^ D < Q := (le_max_right _ _).trans_lt hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [mul_pos (by norm_num : (0 : ℝ) < 6) hP0]
  -- numbers close to `μ` are not roots of unity of order below `Q`
  have hcont : Continuous fun p : ℂ × ℂ => p.1 * Complex.exp (-p.2) := by fun_prop
  have hnear : ∀ᶠ p : ℂ × ℂ in 𝓝 (μ, 0), ∀ q ∈ Finset.Ioo 0 Q,
      (p.1 * Complex.exp (-p.2)) ^ q ≠ 1 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have : ContinuousAt (fun p : ℂ × ℂ => (p.1 * Complex.exp (-p.2)) ^ q) (μ, 0) :=
      (hcont.pow q).continuousAt
    refine this.eventually_ne ?_
    simpa using hroot q (Finset.mem_Ioo.1 hq).1
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  set K : ℝ := 2 * Real.pi * P * Real.log 2 with hK
  have hcm := hζ.mult c₀ (Metric.mem_ball_self hr)
  have h1 : ∀ᶠ c in 𝓝 c₀, ‖deriv (orbit c P) (ζ c) - μ‖ < ε := by
    have := hcm.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with c hc
    rwa [hμ', dist_eq_norm] at hc
  have h2 : ∀ᶠ c in 𝓝 c₀, K * Real.log ‖deriv (orbit c P) (ζ c)‖ < ε ^ 2 := by
    have h3 : ContinuousAt (fun c => K * Real.log ‖deriv (orbit c P) (ζ c)‖) c₀ := by
      refine continuousAt_const.mul (hcm.norm.log ?_)
      change ‖deriv (orbit c₀ P) (ζ c₀)‖ ≠ 0
      rw [hμ', hμ]; exact one_ne_zero
    refine h3.eventually_lt_const ?_
    change K * Real.log ‖deriv (orbit c₀ P) (ζ c₀)‖ < ε ^ 2
    rw [hμ', hμ, Real.log_one, mul_zero]; positivity
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ρ, hρ, fun S hS hSb hSr hl c₁ hc₁ hc₁ρ c hc => ?_⟩
  obtain ⟨k1, k2⟩ := hρ' (show dist c₁ c₀ < ρ by rwa [dist_eq_norm])
  have hfix₁ := hζ.fixed c₁ (hSr hc₁)
  obtain ⟨q₁, ω, hω⟩ := exists_rooted (hSb hc₁) hP hfix₁ (hl c₁ hc₁)
  obtain ⟨t, ht1, ht2⟩ := hω.near_circle (hSb hc₁) hP hfix₁ (hl c₁ hc₁)
  have hωq : ∀ q, 0 < q → ω ^ q = 1 → Q ≤ q := by
    intro q hq hq1
    by_contra hlt
    have hωe : ω = deriv (orbit c₁ P) (ζ c₁) * Complex.exp (-t) := by
      rw [ht1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    refine @hnear (deriv (orbit c₁ P) (ζ c₁), t) ?_ q
      (Finset.mem_Ioo.2 ⟨hq, not_le.1 hlt⟩) (by rw [← hωe]; exact hq1)
    rw [Prod.dist_eq]
    refine max_lt (by rw [dist_eq_norm]; exact k1) ?_
    rw [dist_eq_norm, sub_zero]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (ht2.trans_lt k2)
  obtain ⟨hq₁, hωq₁, -⟩ := hω.near (hSb hc₁) hP hfix₁
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωq₁ hq₁.ne'
  have hball : ∀ x ∈ S, Metric.ball c₀ r ∈ 𝓝 x := fun x hx => Metric.isOpen_ball.mem_nhds (hSr hx)
  have hbound : ∀ x ∈ S, ‖(multiplierPoly P ω).eval x‖ ≤ 12 * P / Q * 36 ^ (P * 2 ^ (P - 1)) := by
    intro x hx
    obtain ⟨q, hq⟩ := rooted_constant hP hS hSb (fun y hy => hζ.cont y (hSr hy))
      (fun y hy => hζ.fixed y (hSr hy))
      (fun y hy => Filter.mem_of_superset (hball y hy) fun z hz => hζ.fixed z hz) hl hc₁ hω hx
    obtain ⟨m1, m2, m3⟩ := hq.near (hSb hx) hP (hζ.fixed x (hSr hx))
    have m4 : (Q : ℝ) ≤ q := by exact_mod_cast hωq q m1 m2
    have m5 := m3 (by exact_mod_cast (hQ1.le.trans m4))
    refine norm_eval_multiplierPoly_small hP hω1 (norm_le_two_of_bounded (hSb hx))
      (hζ.fixed x (hSr hx)) (m5.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) hQ0 m4
  have := diameter_of_near_multiplier hP hω1 hS (fun x hx => norm_le_two_of_bounded (hSb hx)) hh0 hh1
    hbound (by
      change 12 * P / Q * (180 / h) ^ D < 1
      rw [div_mul_eq_mul_div, div_lt_one hQ0]; exact hQ2) hc₁ hc
  refine this.trans (le_trans (le_of_eq ?_) hhη)
  rw [hD]; push_cast; ring

theorem bounded_isClosed : IsClosed bounded := by
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  rw [← hEq]; exact QuadraticTwinMLC.mandelbrot_isClosed

/-- **A small connected bridge** from a parameter where the point is repelling to one where it is
not. -/
theorem exists_bridge {P : ℕ} {c₀ : ℂ} (hc₀ : c₀ ∈ bounded) {ζ : ℂ → ℂ} {r s η : ℝ}
    (hsr : s < r) (hζ : Branch P c₀ ζ r)
    (hl₀ : ‖deriv (orbit c₀ P) (ζ c₀)‖ ≤ 1) {c₁ : ℂ} (hc₁ : c₁ ∈ bounded)
    (hη0 : 0 ≤ η) (hη : ‖c₁ - c₀‖ + η < s) (hl₁ : 1 < ‖deriv (orbit c₁ P) (ζ c₁)‖)
    (hsmall : ∀ S : Set ℂ, IsPreconnected S → S ⊆ bounded → S ⊆ Metric.ball c₀ r →
      (∀ c ∈ S, 1 < ‖deriv (orbit c P) (ζ c)‖) → c₁ ∈ S → ∀ c ∈ S, ‖c - c₁‖ ≤ η) :
    ∃ K : Set ℂ, IsPreconnected K ∧ K ⊆ bounded ∧ c₁ ∈ K ∧ K ⊆ Metric.closedBall c₁ η ∧
      ∃ b ∈ K, ‖deriv (orbit b P) (ζ b)‖ ≤ 1 := by
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  haveI : CompactSpace QuadraticTwinMLC.mandelbrot :=
    isCompact_iff_compactSpace.1 QuadraticTwinMLC.mandelbrot_isCompact
  haveI : PreconnectedSpace QuadraticTwinMLC.mandelbrot :=
    Subtype.preconnectedSpace MandelbrotConnected.mandelbrot_isConnected.isPreconnected
  set l : ℂ → ℝ := fun c => ‖deriv (orbit c P) (ζ c)‖ with hl
  have hlc : ContinuousOn l (Metric.ball c₀ r) := fun c hc => (hζ.mult c hc).norm.continuousWithinAt
  have hsb : Metric.closedBall c₀ s ⊆ Metric.ball c₀ r := Metric.closedBall_subset_ball hsr
  have hc₁s : ‖c₁ - c₀‖ < s := by linarith
  have key : ∀ a, 1 < a → a < l c₁ → ∃ K : Set ℂ, IsPreconnected K ∧ K ⊆ bounded ∧ c₁ ∈ K ∧
      K ⊆ Metric.closedBall c₁ η ∧ ∃ b ∈ K, l b ≤ a := by
    intro a ha hac
    set G : Set ℂ := Metric.ball c₀ s ∩ l ⁻¹' Ioi a with hG
    have hGo : IsOpen G :=
      (hlc.mono ((Metric.ball_subset_closedBall).trans hsb)).isOpen_inter_preimage Metric.isOpen_ball
        isOpen_Ioi
    set F : Set ℂ := Metric.closedBall c₀ s ∩ l ⁻¹' Ici a with hF
    have hFc : IsClosed F := (hlc.mono hsb).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      isClosed_Ici
    have hGF : G ⊆ F := fun x hx => ⟨Metric.ball_subset_closedBall hx.1, show a ≤ l x from le_of_lt (show a < l x from hx.2)⟩
    set O : Set QuadraticTwinMLC.mandelbrot := Subtype.val ⁻¹' G with hO
    have hOo : IsOpen O := hGo.preimage continuous_subtype_val
    have hOne : O ≠ univ := by
      intro h
      have : (⟨c₀, by rw [hEq]; exact hc₀⟩ : QuadraticTwinMLC.mandelbrot) ∈ O := by rw [h]; trivial
      exact absurd (ha.trans this.2) (not_lt.2 hl₀)
    have hclO : closure O ⊆ Subtype.val ⁻¹' F :=
      closure_minimal (preimage_mono hGF) (hFc.preimage continuous_subtype_val)
    obtain ⟨K, hK1, hK2, hK3, b, hb, hbO⟩ := exists_connected_to_boundary hOo hOne
      (x := ⟨c₁, by rw [hEq]; exact hc₁⟩) ⟨by rwa [Metric.mem_ball, dist_eq_norm], hac⟩
    have hKc : IsPreconnected (Subtype.val '' K) := hK2.image _ continuous_subtype_val.continuousOn
    have hKb : Subtype.val '' K ⊆ bounded := by rintro _ ⟨x, -, rfl⟩; exact mem_bounded x
    have hKF : Subtype.val '' K ⊆ F := by rintro _ ⟨x, hx, rfl⟩; exact hclO (hK1 hx)
    have hKs := hsmall _ hKc hKb (fun x hx => hsb (hKF hx).1) (fun x hx => ha.trans_le (hKF hx).2)
      ⟨_, hK3, rfl⟩
    refine ⟨_, hKc, hKb, ⟨_, hK3, rfl⟩, fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hKs x hx, b, ⟨b, hb, rfl⟩, ?_⟩
    by_contra hcon
    refine hbO ⟨?_, not_le.1 hcon⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have := hKs b ⟨b, hb, rfl⟩
    calc ‖(b : ℂ) - c₀‖ ≤ ‖(b : ℂ) - c₁‖ + ‖c₁ - c₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < s := by linarith
  choose! K h1 h2 h3 h4 h5 using key
  set U : Set ℂ := ⋃ a : Ioo 1 (l c₁), K (a : ℝ) with hU
  have hUc : IsPreconnected U := isPreconnected_iUnion ⟨c₁, mem_iInter.2 fun a => h3 a a.2.1 a.2.2⟩
    fun a => h1 a a.2.1 a.2.2
  have hUcl : closure U ⊆ Metric.closedBall c₁ η :=
    closure_minimal (iUnion_subset fun a => h4 a a.2.1 a.2.2) Metric.isClosed_closedBall
  obtain ⟨a₀, ha₀⟩ := exists_between hl₁
  have hc₁U : c₁ ∈ closure U := subset_closure (mem_iUnion.2 ⟨⟨a₀, ha₀⟩, h3 a₀ ha₀.1 ha₀.2⟩)
  refine ⟨closure U, hUc.closure, closure_minimal (iUnion_subset fun a => h2 a a.2.1 a.2.2)
    bounded_isClosed, hc₁U, hUcl, ?_⟩
  have hcomp : IsCompact (closure U) :=
    (isCompact_closedBall c₁ η).of_isClosed_subset isClosed_closure hUcl
  have hsub : closure U ⊆ Metric.ball c₀ r := fun x hx => by
    have k1 := hUcl hx
    rw [Metric.mem_closedBall, dist_eq_norm] at k1
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖x - c₀‖ ≤ ‖x - c₁‖ + ‖c₁ - c₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r := by linarith
  obtain ⟨b, hb, hbmin⟩ := hcomp.exists_isMinOn ⟨c₁, hc₁U⟩ (hlc.mono hsub)
  refine ⟨b, hb, ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  rcases lt_or_ge a (l c₁) with h | h
  · obtain ⟨b', hb', hb'a⟩ := h5 a ha h
    exact (hbmin (subset_closure (mem_iUnion.2 ⟨⟨a, ha, h⟩, hb'⟩))).trans hb'a
  · exact (hbmin hc₁U).trans h

/-- **Small connected neighborhoods at the edge points that do not repeat.**  Let `f_c^P` have a
fixed point whose multiplier has modulus one and is not a root of unity.  Then every neighborhood of
`c` in the Mandelbrot set contains a connected one. -/
theorem exists_connected_nhds_of_irrational {P : ℕ} (hP : 0 < P) (c : QuadraticTwinMLC.mandelbrot)
    {y : ℂ} (hfix : orbit (c : ℂ) P y = y) (hl : ‖deriv (orbit (c : ℂ) P) y‖ = 1)
    (hroot : ∀ k, 0 < k → deriv (orbit (c : ℂ) P) y ^ k ≠ 1) {W : Set QuadraticTwinMLC.mandelbrot}
    (hW : W ∈ 𝓝 c) : ∃ N ∈ 𝓝 c, IsConnected N ∧ N ⊆ W := by
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  have hcb := mem_bounded c
  obtain ⟨ζ, z1, z2, z3, z4⟩ := exists_analytic_motion hfix
    (fun h => hroot 1 one_pos (by rw [pow_one]; exact h))
  set μ := deriv (orbit (c : ℂ) P) y with hμ
  have hμ' : deriv (orbit (c : ℂ) P) (ζ c) = μ := by rw [z1]
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    ((z2.eventually_analyticAt.and z4.eventually_analyticAt).and z3)
  have hB : Branch P c ζ r := ⟨fun x hx => (hr' x hx).1.1.continuousAt, fun x hx => (hr' x hx).2,
    fun x hx => (hr' x hx).1.2.continuousAt⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5⟩ := exists_connected_side z4
    (show ‖deriv (orbit (c : ℂ) P) (ζ c)‖ = 1 by rw [hμ', hl])
    (by rw [hμ']; exact multiplier_not_constant hP hl z3) (ε := min 1 (min ε r)) (by positivity)
  set l : ℂ → ℝ := fun c => ‖deriv (orbit c P) (ζ c)‖ with hldef
  have hVs : ∀ x ∈ V, ‖x - c‖ < 1 ∧ ‖x - c‖ < ε ∧ x ∈ Metric.ball (c : ℂ) r := fun x hx => by
    have := hV3 hx
    rw [Metric.mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff] at this
    exact ⟨this.1, this.2.1, by rw [Metric.mem_ball, dist_eq_norm]; exact this.2.2⟩
  set L : Set ℂ := {x | x ∈ V ∧ l x ≤ 1} with hL
  have hLb : L ⊆ bounded := hV5.trans (closure_minimal (fun x hx => by
    refine mem_bounded_of_attracting ?_ hP (hB.fixed x (hVs x hx.1).2.2) hx.2
    have h1 := norm_sub_norm_le x (c : ℂ)
    linarith [(hVs x hx.1).1, norm_le_two_of_bounded hcb]) bounded_isClosed)
  have hcL : (c : ℂ) ∈ L := ⟨hV2, by simp only [hldef]; rw [hμ', hl]⟩
  obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.1 hV1 c hV2
  set s' : ℝ := min (s / 2) (r / 2) with hs'
  have hs'0 : 0 < s' := by positivity
  have hs's : s' < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hs'r : s' < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  obtain ⟨ρ, hρ, hsmall⟩ := exists_small_pieces hP hl hroot hr hB hμ' (half_pos hs'0)
  set T : Set ℂ := {x | x ∈ bounded ∧ ‖x - c‖ < min ρ (s' / 2) ∧ 1 < l x} with hT
  have hbr : ∀ x ∈ T, ∃ K : Set ℂ, IsPreconnected K ∧ K ⊆ bounded ∧ x ∈ K ∧
      K ⊆ Metric.closedBall x (s' / 2) ∧ ∃ b ∈ K, l b ≤ 1 := by
    rintro x ⟨hx1, hx2, hx3⟩
    rw [lt_min_iff] at hx2
    exact exists_bridge hcb hs'r hB (by rw [hμ', hl]) hx1 (by positivity) (by linarith) hx3
      fun S k1 k2 k3 k4 k5 => hsmall S k1 k2 k3 k4 x k5 hx2.1
  choose! K g1 g2 g3 g4 g5 using hbr
  have hKV : ∀ x ∈ T, K x ⊆ V := fun x hx z hz => by
    refine hsV ?_
    have k1 := g4 x hx hz
    rw [Metric.mem_closedBall, dist_eq_norm] at k1
    have k2 := (lt_min_iff.1 hx.2.1).2
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - c‖ ≤ ‖z - x‖ + ‖x - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < s := by linarith
  set N : Set ℂ := L ∪ ⋃ x ∈ T, K x with hN
  have hNb : N ⊆ bounded := union_subset hLb (iUnion₂_subset g2)
  have hNV : N ⊆ V := union_subset (fun x hx => hx.1) (iUnion₂_subset hKV)
  have hNc : IsPreconnected N := by
    refine isPreconnected_of_forall (c : ℂ) fun z hz => ?_
    rcases hz with hz | hz
    · exact ⟨L, subset_union_left, hcL, hz, hV4⟩
    · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨b, hb, hb1⟩ := g5 x hx
      refine ⟨L ∪ K x, union_subset_union_right _ (subset_iUnion₂ (s := fun x _ => K x) x hx),
        Or.inl hcL, Or.inr hz, IsPreconnected.union b ⟨hKV x hx hb, hb1⟩ hb hV4 (g1 x hx)⟩
  refine ⟨Subtype.val ⁻¹' N, ?_, ⟨⟨c, Or.inl hcL⟩, ?_⟩, ?_⟩
  · refine Metric.mem_nhds_iff.2 ⟨min ρ (s' / 2), by positivity, fun x hx => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hx
    rcases le_or_gt (l x) 1 with h | h
    · refine Or.inl ⟨hsV ?_, h⟩
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [(lt_min_iff.1 hx).2]
    · have hxT : (x : ℂ) ∈ T := ⟨mem_bounded x, hx, h⟩
      exact Or.inr (mem_iUnion₂.2 ⟨x, hxT, g3 x hxT⟩)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (by rw [hEq]; exact hNb)]
    exact hNc
  · intro x hx
    refine hεW ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact (hVs x (hNV hx)).2.1

/-- **Small connected neighborhoods at a parameter with a cycle that is not repelling**, as long as
no power of the multiplier is one: the interior points of a hyperbolic component, and the edge points
that do not repeat. -/
theorem shrinking_connected_nhds_of_nonrepelling {P : ℕ} (hP : 0 < P)
    (c : QuadraticTwinMLC.mandelbrot) {y : ℂ} (hfix : orbit (c : ℂ) P y = y)
    (hl : ‖deriv (orbit (c : ℂ) P) y‖ ≤ 1)
    (hroot : ∀ k, 0 < k → deriv (orbit (c : ℂ) P) y ^ k ≠ 1) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot, (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧ Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  refine CutpointSeparation.exists_shrinking_connected_nhds fun W hW => ?_
  rcases hl.eq_or_lt with hl | hl
  · exact exists_connected_nhds_of_irrational hP c hfix hl hroot hW
  · have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
    have hcA : (c : ℂ) ∈ Attr P :=
      ⟨by linarith [norm_le_two_of_bounded (mem_bounded c)], y, hfix, hl⟩
    obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 (isOpen_attr P) c hcA
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
    refine ⟨Subtype.val ⁻¹' Metric.ball (c : ℂ) (min r ε), ?_, ⟨⟨c, ?_⟩, ?_⟩, ?_⟩
    · exact (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (Metric.mem_ball_self (lt_min hr hε))
    · exact Metric.mem_ball_self (lt_min hr hε)
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2]
      · exact (convex_ball _ _).isPreconnected
      · exact (((Metric.ball_subset_ball (min_le_left _ _)).trans hrA).trans
          (attr_subset_bounded hP)).trans hEq.ge
    · intro x hx
      exact hεW (Metric.ball_subset_ball (min_le_right _ _) hx)

/-- The theorem is about actual parameters: the closure of every component of the parameters with an
attracting point fixed by `f_c^P` has one for each such multiplier. -/
theorem exists_edge_parameter {P : ℕ} (hP : 0 < P) {c₁ : ℂ} (hc₁ : c₁ ∈ Attr P) {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hroot : ∀ k, 0 < k → μ ^ k ≠ 1) :
    ∃ c : QuadraticTwinMLC.mandelbrot,
      (c : ℂ) ∈ closure (connectedComponentIn (Attr P) c₁) ∧
      (∃ y, orbit (c : ℂ) P y = y ∧ deriv (orbit (c : ℂ) P) y = μ) ∧
      ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot, (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
        (𝓝 c).HasAntitoneBasis N ∧ Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  obtain ⟨c, hc, y, hy, hd⟩ := exists_multiplier_in_closure hP hc₁ hμ
  have hcb : c ∈ bounded := closure_minimal
    ((connectedComponentIn_subset _ _).trans (attr_subset_bounded hP)) bounded_isClosed hc
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  exact ⟨⟨c, hEq.ge hcb⟩, hc, ⟨y, hy, hd⟩, shrinking_connected_nhds_of_nonrepelling hP _ hy
    (by change ‖deriv (orbit c P) y‖ ≤ 1; rw [hd, hμ])
    (by change ∀ k, 0 < k → deriv (orbit c P) y ^ k ≠ 1; rw [hd]; exact hroot)⟩

end ComponentEdges
