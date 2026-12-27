import RepellingLanding
import QuadraticPeriodicMotion

/-!
# Parameters with an attracting cycle

1. `critical_tendsto`: every attracting cycle attracts the critical point.  So a parameter with an
   attracting cycle lies in the Mandelbrot set (`mem_bounded_of_attracting`), and it has only one
   attracting cycle (`attracting_unique`).
2. `exists_near_multiplier`: if a point fixed by `f_c^n` has multiplier `ω₀`, then every `ω` close
   to `ω₀` is the multiplier of a point fixed by `f_d^n` for some `d` close to `c`.
3. `exists_attracting_of_near_one`: the sum of `1 / (λ - 1)` over all points fixed by `f_c^n` is
   zero.  So a multiplier `1 + t` with small `t > 0` forces an attracting cycle.
4. `exists_multiplier_in_component`: on a component of the parameters with an attracting cycle the
   multiplier takes every value in the open unit disc, and on its closure every value of modulus
   one (`exists_multiplier_in_closure`).
5. `attr_disjoint_tangent`: a parameter with an attracting cycle has no periodic point of
   multiplier one.
-/

open Set Filter Topology QuadraticEscape
namespace AttractingParameters
open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites

/-- Inverse branches of the map extend as long as they avoid the critical value. -/
theorem exists_branch_step {c : ℂ} {D : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D) {y : ℂ}
    (hy : y ∈ D) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) (hc : ∀ w ∈ D, h w ≠ c) {p : ℂ}
    (hp : p ^ 2 + c = h y) :
    ∃ h' : ℂ → ℂ, DifferentiableOn ℂ h' D ∧ h' y = p ∧ ∀ w ∈ D, h' w ^ 2 + c = h w := by
  obtain ⟨H, hH, hHe⟩ := exists_log_of_convex hD hDo ⟨y, hy⟩ (f := fun w => h w - c)
    (hh.sub_const c) fun w hw => sub_ne_zero.2 (hc w hw)
  have hsq : ∀ w ∈ D, Complex.exp (H w / 2) ^ 2 = h w - c := fun w hw => by
    rw [← Complex.exp_nat_mul, ← hHe w hw]; congr 1; push_cast; ring
  have hd : DifferentiableOn ℂ (fun w => Complex.exp (H w / 2)) D := (hH.div_const 2).cexp
  have hpp : p ^ 2 = Complex.exp (H y / 2) ^ 2 := by rw [hsq y hy, ← hp]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hpp with h1 | h1
  · exact ⟨_, hd, h1.symm, fun w hw => by rw [hsq w hw]; ring⟩
  · exact ⟨fun w => -Complex.exp (H w / 2), hd.neg, h1.symm, fun w hw => by
      rw [neg_sq, hsq w hw]; ring⟩

theorem orbit_one (c z : ℂ) : orbit c 1 z = z ^ 2 + c := rfl

theorem orbit_succ' (c z : ℂ) (n : ℕ) : orbit c (n + 1) z = orbit c n (z ^ 2 + c) := by
  rw [orbit_add', orbit_one]

/-- A disc around an attracting point that the iterate maps into itself, contracting to it. -/
theorem exists_trap {c y : ℂ} {n : ℕ} (hfix : orbit c n y = y) (hl : ‖deriv (orbit c n) y‖ < 1) :
    ∃ r > 0, ∃ q < 1, 0 ≤ q ∧ ∀ w ∈ Metric.ball y r, ‖orbit c n w - y‖ ≤ q * ‖w - y‖ := by
  obtain ⟨q, h1, h2⟩ := exists_between hl
  have hq0 : 0 ≤ q := (norm_nonneg _).trans h1.le
  have h3 := (hasDerivAt_iff_isLittleO.1 (differentiable_orbit c n y).hasDerivAt).def (sub_pos.2 h1)
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨r, hr, q, h2, hq0, fun w hw => ?_⟩
  have h5 : ‖orbit c n w - orbit c n y - (w - y) • deriv (orbit c n) y‖ ≤
      (q - ‖deriv (orbit c n) y‖) * ‖w - y‖ := h4 hw
  rw [hfix] at h5
  have h6 := norm_sub_norm_le (orbit c n w - y) ((w - y) • deriv (orbit c n) y)
  rw [norm_smul] at h6
  nlinarith

theorem trap_iterate {c y : ℂ} {n : ℕ} {r q : ℝ} (hq : q < 1) (hq0 : 0 ≤ q)
    (h : ∀ w ∈ Metric.ball y r, ‖orbit c n w - y‖ ≤ q * ‖w - y‖) {w : ℂ}
    (hw : w ∈ Metric.ball y r) (j : ℕ) :
    orbit c (n * j) w ∈ Metric.ball y r ∧ ‖orbit c (n * j) w - y‖ ≤ q ^ j * ‖w - y‖ := by
  induction j with
  | zero => exact ⟨hw, by simp [orbit]⟩
  | succ j ih =>
    have h1 : orbit c (n * (j + 1)) w = orbit c n (orbit c (n * j) w) := by
      rw [← orbit_add']; congr 1; ring
    have h2 := h _ ih.1
    rw [← h1] at h2
    have h3 : ‖orbit c (n * (j + 1)) w - y‖ ≤ ‖orbit c (n * j) w - y‖ :=
      h2.trans (mul_le_of_le_one_left (norm_nonneg _) hq.le)
    refine ⟨?_, h2.trans ?_⟩
    · have := ih.1
      rw [mem_ball_iff_norm] at this ⊢; linarith
    · rw [pow_succ, mul_comm (q ^ j), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 hq0

/-- **Every attracting cycle attracts the critical point.** -/
theorem critical_tendsto {c y : ℂ} (hc : ‖c‖ ≤ 3) {n : ℕ} (hn : 0 < n) (hfix : orbit c n y = y)
    (hl : ‖deriv (orbit c n) y‖ < 1) :
    ∃ i, Tendsto (fun j => orbit c (n * j) (orbit c i 0)) atTop (𝓝 y) := by
  obtain ⟨r, hr, q, hq, hq0, htrap⟩ := exists_trap hfix hl
  suffices h : ∃ i, orbit c i 0 ∈ Metric.ball y r by
    obtain ⟨i, hi⟩ := h
    refine ⟨i, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    have h1 : Tendsto (fun j : ℕ => q ^ j * ‖orbit c i 0 - y‖) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ‖orbit c i 0 - y‖
      rwa [zero_mul] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (trap_iterate hq hq0 htrap hi j).2) h1
  by_contra hcon
  push Not at hcon
  set mu := deriv (orbit c n) y with hmu
  have hmu0 : mu ≠ 0 := by
    intro h0
    have : ∃ j < n, orbit c j y = 0 := by
      by_contra h1
      push Not at h1
      have : ∀ m ≤ n, deriv (orbit c m) y ≠ 0 := by
        intro m
        induction m with
        | zero => intro _; rw [show orbit c 0 = id from rfl, deriv_id]; exact one_ne_zero
        | succ m ih =>
          intro hm
          rw [deriv_orbit_succ]
          exact mul_ne_zero (mul_ne_zero two_ne_zero (h1 m (by omega))) (ih (by omega))
      exact this n le_rfl h0
    obtain ⟨j, hj, hj0⟩ := this
    refine hcon (n - j) ?_
    rw [← hj0, ← orbit_add', Nat.sub_add_cancel hj.le, hfix]
    exact Metric.mem_ball_self hr
  have hesc : ∀ w ∈ Metric.ball y r, escape c w = 0 := by
    intro w hw
    obtain ⟨C, hC⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn
      (continuous_escape_right c).continuousOn
    have h1 : ∀ j : ℕ, (2 : ℝ) ^ j * escape c w ≤ C := by
      intro j
      have h2 := hC _ (Metric.ball_subset_closedBall (trap_iterate hq hq0 htrap hw j).1)
      rw [escape_iterate, Real.norm_of_nonneg (by have := escape_nonneg c w; positivity)] at h2
      refine le_trans ?_ h2
      have := escape_nonneg c w
      gcongr
      · norm_num
      · exact Nat.le_mul_of_pos_left j hn
    by_contra h0
    have h3 : 0 < escape c w := lt_of_le_of_ne (escape_nonneg c w) (Ne.symm h0)
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_gt_atTop
      (C / escape c w)).exists
    rw [div_lt_iff₀ h3] at hj
    exact absurd (h1 j) (not_le.2 hj)
  -- inverse branches of all iterates
  set P : ℕ → ℂ := fun k => orbit c ((n - 1) * k) y with hP
  have hPfix : ∀ k, orbit c n (P k) = P k := fun k => by
    simp only [hP]; rw [← orbit_add', add_comm, orbit_add', hfix]
  have hPstep : ∀ k, P (k + 1) ^ 2 + c = P k := fun k => by
    have h1 : P (k + 1) = orbit c (n - 1) (P k) := by
      simp only [hP]; rw [← orbit_add']; congr 1; ring
    rw [h1, ← orbit_one, ← orbit_add', Nat.add_sub_cancel' hn, hPfix]
  have hbr : ∀ k, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball y r) ∧ g y = P k ∧
      ∀ w ∈ Metric.ball y r, orbit c k (g w) = w := by
    intro k
    induction k with
    | zero => exact ⟨id, differentiableOn_id, by simp [hP, orbit], fun w _ => rfl⟩
    | succ k ih =>
      obtain ⟨g, h1, h2, h3⟩ := ih
      obtain ⟨g', k1, k2, k3⟩ := exists_branch_step (convex_ball y r) Metric.isOpen_ball
        (Metric.mem_ball_self hr) h1 (fun w hw h => by
          refine hcon (k + 1) ?_
          have e1 : g w = c := h
          have e2 := h3 w hw
          rw [e1] at e2
          rw [orbit_succ', zero_pow two_ne_zero, zero_add, e2]
          exact hw) (p := P (k + 1)) (by rw [hPstep, h2])
      exact ⟨g', k1, k2, fun w hw => by rw [orbit_succ', k3 w hw, h3 w hw]⟩
  have hbound : ∀ j : ℕ, 1 ≤ ‖mu‖ ^ j * (3 / (r / 2)) := by
    intro j
    obtain ⟨g, h1, h2, h3⟩ := hbr (n * j)
    have hgy : g y = y := by
      rw [h2]; simp only [hP]
      rw [show (n - 1) * (n * j) = n * ((n - 1) * j) by ring, orbit_mul_of_fixed hfix]
    have h4 : ‖deriv g y‖ ≤ 3 / (r / 2) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
        (h1.mono ?_).diffContOnCl fun w hw => ?_
      · rw [closure_ball y (half_pos hr).ne']
        exact Metric.closedBall_subset_ball (half_lt_self hr)
      · have hw' : w ∈ Metric.ball y r := (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_ball (half_lt_self hr))) hw
        refine norm_le_three hc ?_
        have h5 := escape_iterate c (g w) (n * j)
        rw [h3 w hw', hesc w hw'] at h5
        have : (0 : ℝ) < 2 ^ (n * j) := by positivity
        nlinarith [escape_nonneg c (g w)]
    have h5 : mu ^ j * deriv g y = 1 := by
      have k1 : HasDerivAt g (deriv g y) y :=
        ((h1 y (Metric.mem_ball_self hr)).differentiableAt
          (Metric.ball_mem_nhds y hr)).hasDerivAt
      have k2 : HasDerivAt (orbit c (n * j)) (mu ^ j) (g y) := by
        rw [hgy, ← deriv_orbit_mul_of_fixed hfix]
        exact (differentiable_orbit c _ y).hasDerivAt
      have k3 := k2.comp y k1
      have k4 : (orbit c (n * j) ∘ g) =ᶠ[𝓝 y] id := by
        filter_upwards [Metric.ball_mem_nhds y hr] with w hw using h3 w hw
      exact (k3.congr_of_eventuallyEq k4.symm).unique (hasDerivAt_id y)
    calc (1 : ℝ) = ‖mu‖ ^ j * ‖deriv g y‖ := by rw [← norm_pow, ← norm_mul, h5, norm_one]
      _ ≤ _ := by gcongr
  have h6 : Tendsto (fun j : ℕ => ‖mu‖ ^ j * (3 / (r / 2))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg mu) hl).mul_const (3 / (r / 2))
    rwa [zero_mul] at this
  exact absurd (ge_of_tendsto' h6 hbound) (by norm_num)

/-- A parameter with an attracting cycle lies in the Mandelbrot set. -/
theorem mem_bounded_of_attracting {c y : ℂ} (hc : ‖c‖ ≤ 3) {n : ℕ} (hn : 0 < n)
    (hfix : orbit c n y = y) (hl : ‖deriv (orbit c n) y‖ < 1) : c ∈ bounded := by
  obtain ⟨i, hi⟩ := critical_tendsto hc hn hfix hl
  have h1 : escape c 0 = 0 := by
    by_contra h0
    have h2 : 0 < escape c 0 := lt_of_le_of_ne (escape_nonneg c 0) (Ne.symm h0)
    have h3 := ((continuous_escape_right c).tendsto y).comp hi
    have h4 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * escape c 0) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const h2
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun j => ?_) h4) _ h3
    change (2 : ℝ) ^ j * escape c 0 ≤ escape c (orbit c (n * j) (orbit c i 0))
    rw [escape_iterate, escape_iterate, ← mul_assoc, ← pow_add]
    gcongr
    · norm_num
    · exact (Nat.le_mul_of_pos_left j hn).trans (Nat.le_add_right _ _)
  change parameterEscape c = 0
  rw [parameterEscape_critical, h1, mul_zero]

/-- Points of one cycle have the same multiplier. -/
theorem deriv_along_cycle {c y : ℂ} {N : ℕ} (hN : 0 < N) (hfix : orbit c N y = y) (k : ℕ) :
    deriv (orbit c N) (orbit c k y) = deriv (orbit c N) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    set z := orbit c k y with hz
    have hzf : orbit c N z = z := by rw [hz, ← orbit_add', add_comm, orbit_add', hfix]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [← ih]
    change deriv (orbit c (M + 1)) (z ^ 2 + c) = _
    -- both sides are products over the cycle
    have h1 : ∀ x, deriv (orbit c (M + 1)) x = 2 * x * deriv (orbit c M) (x ^ 2 + c) := by
      intro x
      have e1 : orbit c (M + 1) = orbit c M ∘ fun x => x ^ 2 + c := by
        funext x; exact orbit_succ' c x M
      have k1 : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * x) x := by
        have := (hasDerivAt_pow 2 x).add_const c
        simpa using this
      rw [e1, deriv_comp x (differentiable_orbit c M _) k1.differentiableAt, k1.deriv]; ring
    rw [h1 z, deriv_orbit_succ]
    have h2 : orbit c M (z ^ 2 + c) = z := by rw [← orbit_succ']; exact hzf
    rw [h2]

/-- **There is at most one attracting cycle**: two attracting points of one iterate have the same
multiplier. -/
theorem attracting_unique {c y y' : ℂ} (hc : ‖c‖ ≤ 3) {N : ℕ} (hN : 0 < N) (hfix : orbit c N y = y)
    (hfix' : orbit c N y' = y') (hl : ‖deriv (orbit c N) y‖ < 1)
    (hl' : ‖deriv (orbit c N) y'‖ < 1) : deriv (orbit c N) y = deriv (orbit c N) y' := by
  have key : ∀ y y' : ℂ, orbit c N y = y → ∀ i i' : ℕ, i ≤ i' →
      Tendsto (fun j => orbit c (N * j) (orbit c i 0)) atTop (𝓝 y) →
      Tendsto (fun j => orbit c (N * j) (orbit c i' 0)) atTop (𝓝 y') →
      deriv (orbit c N) y = deriv (orbit c N) y' := by
    intro y y' hf i i' hii h1 h2
    have h3 : Tendsto (fun j => orbit c (N * j) (orbit c i' 0)) atTop (𝓝 (orbit c (i' - i) y)) := by
      refine (((differentiable_orbit c (i' - i)).continuous.tendsto y).comp h1).congr fun j => ?_
      change orbit c (i' - i) (orbit c (N * j) (orbit c i 0)) = _
      rw [← orbit_add', ← orbit_add', ← orbit_add']; congr 1; omega
    rw [tendsto_nhds_unique h2 h3, deriv_along_cycle hN hf]
  obtain ⟨i, hi⟩ := critical_tendsto hc hN hfix hl
  obtain ⟨i', hi'⟩ := critical_tendsto hc hN hfix' hl'
  rcases le_total i i' with h | h
  · exact key y y' hfix i i' h hi hi'
  · exact (key y' y hfix' i' i h hi' hi).symm


section Polynomial
open Polynomial

/-- The degree bound for `multiplierPoly`, for every `ω`. -/
theorem natDegree_multiplierPoly_le_any {P : ℕ} (hP : 0 < P) (ω : ℂ) :
    (multiplierPoly P ω).natDegree ≤ P * 2 ^ (P - 1) := by
  set b := ‖ω‖ + 1 with hb
  have hb1 : 1 ≤ b := by rw [hb]; linarith [norm_nonneg ω]
  refine natDegree_le_of_growth (C := (4 + b) ^ (P * 2 ^ P)) (R := 1) fun x hx => ?_
  have hs1 : 1 ≤ Real.sqrt ‖x‖ := Real.one_le_sqrt.2 hx
  have hsq : Real.sqrt ‖x‖ ^ 2 = ‖x‖ := Real.sq_sqrt (norm_nonneg _)
  set s := Real.sqrt ‖x‖ with hs
  have h2 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : (2 * (1 + s)) ^ P + ‖ω‖ ≤ ((4 + b) * s) ^ P := by
    have h3 : (2 * (1 + s)) ^ P ≤ (4 * s) ^ P := pow_le_pow_left₀ (by linarith) (by linarith) P
    have h4 : (4 * s) ^ P + (b * s) ^ P ≤ (4 * s + b * s) ^ P :=
      pow_add_pow_le (by positivity) (by positivity) hP.ne'
    have h5 : ‖ω‖ ≤ (b * s) ^ P := by
      have h6 : 1 ≤ b * s := by nlinarith
      calc ‖ω‖ ≤ b * s := by nlinarith
        _ ≤ (b * s) ^ P := le_self_pow₀ h6 hP.ne'
    rw [← add_mul] at h4
    linarith
  obtain ⟨m, k1, k2, k3⟩ := eval_multiplierPoly hP ω x
  rw [k3, show ‖(m.map fun z => deriv (orbit x P) z - ω).prod‖ =
    (m.map fun z => ‖deriv (orbit x P) z - ω‖).prod by
      have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (m.map fun z => deriv (orbit x P) z - ω)
      rw [Multiset.map_map] at this; exact this]
  calc _ ≤ (m.map fun _ => ((4 + b) * s) ^ P).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun z hz => ?_
        have h4 := norm_multiplier_le hP ((k2 z).1 hz) (by linarith) hsq.ge
        exact (norm_sub_le _ _).trans (by linarith)
    _ = (((4 + b) * s) ^ P) ^ 2 ^ P := by rw [Multiset.map_const', Multiset.prod_replicate, k1]
    _ = (4 + b) ^ (P * 2 ^ P) * (s ^ 2) ^ (P * 2 ^ (P - 1)) := by
        rw [← pow_mul, mul_pow, ← pow_mul, h2]; congr 2; ring
    _ = _ := by rw [hsq]

/-- A polynomial without roots near `a` is not much smaller at `a` than elsewhere. -/
theorem eval_le_of_no_root {p : ℂ[X]} {D : ℕ} (hp : p.natDegree ≤ D) {a x : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ r ∈ p.roots, ε ≤ ‖a - r‖) : ‖p.eval x‖ ≤ ‖p.eval a‖ * (1 + ‖x - a‖ / ε) ^ D := by
  have hval : ∀ w, ‖p.eval w‖ = ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖w - r‖).prod := by
    intro w
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
    congr 1
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map fun r => w - r)
    rw [Multiset.map_map] at this
    exact this
  set q := 1 + ‖x - a‖ / ε with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ ‖x - a‖ / ε := by positivity
                         linarith
  have h1 : (p.roots.map fun r => ‖x - r‖).prod ≤ (p.roots.map fun r => q * ‖a - r‖).prod := by
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun r _ => norm_nonneg _) fun r hr => ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub x a r
    have h4 : ‖x - a‖ ≤ ‖x - a‖ / ε * ‖a - r‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      exact mul_le_mul_of_nonneg_left (h r hr) (norm_nonneg _)
    rw [hq, add_mul, one_mul]; linarith
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate] at h1
  have h0 : 0 ≤ (p.roots.map fun r => ‖a - r‖).prod := Multiset.prod_nonneg fun r hr => by
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hr; exact norm_nonneg _
  rw [hval, hval]
  calc _ ≤ ‖p.leadingCoeff‖ * (q ^ p.roots.card * (p.roots.map fun r => ‖a - r‖).prod) := by gcongr
    _ ≤ ‖p.leadingCoeff‖ * (q ^ D * (p.roots.map fun r => ‖a - r‖).prod) := by
        gcongr
        exact (card_roots' p).trans hp
    _ = _ := by ring

/-- **Nearby multipliers are realized by nearby parameters.** -/
theorem exists_near_multiplier {n : ℕ} (hn : 0 < n) {c₀ z₀ ω₀ : ℂ} (hfix : orbit c₀ n z₀ = z₀)
    (hd : deriv (orbit c₀ n) z₀ = ω₀) {x₁ : ℂ} (hx₁ : (multiplierPoly n ω₀).eval x₁ ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ω in 𝓝 ω₀, ∃ c z, ‖c - c₀‖ < ε ∧ orbit c n z = z ∧ deriv (orbit c n) z = ω := by
  have hcont : ∀ c, Continuous fun ω => (multiplierPoly n ω).eval c := by
    intro c
    simp only [eval_multiplierPoly_roots hn]
    generalize ((fixedPoly n).map (evalRingHom c)).roots = m
    induction m using Multiset.induction_on with
    | empty => simpa using continuous_const
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (continuous_const.sub continuous_id).mul ih
  have h0 : (multiplierPoly n ω₀).eval c₀ = 0 := by
    rw [eval_multiplierPoly_roots hn]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z₀, (mem_roots_fixedPoly hn _ _).2 hfix, by
      rw [hd, sub_self]⟩)
  set K := (1 + ‖x₁ - c₀‖ / ε) ^ (n * 2 ^ (n - 1)) with hK
  have h1 : Tendsto (fun ω => ‖(multiplierPoly n ω).eval c₀‖ * K) (𝓝 ω₀) (𝓝 0) := by
    have := ((hcont c₀).norm.tendsto ω₀).mul_const K
    rwa [h0, norm_zero, zero_mul] at this
  have h2 : Tendsto (fun ω => ‖(multiplierPoly n ω).eval x₁‖) (𝓝 ω₀)
      (𝓝 ‖(multiplierPoly n ω₀).eval x₁‖) := (hcont x₁).norm.tendsto ω₀
  filter_upwards [h1.eventually_lt h2 (norm_pos_iff.2 hx₁)] with ω hω
  by_contra hcon
  push Not at hcon
  refine absurd (eval_le_of_no_root (natDegree_multiplierPoly_le_any hn ω) (x := x₁) hε
    fun r hr => ?_) (not_le.2 hω)
  by_contra hlt
  push Not at hlt
  have h3 : (multiplierPoly n ω).eval r = 0 := (mem_roots'.1 hr).2
  rw [eval_multiplierPoly_roots hn, Multiset.prod_eq_zero_iff] at h3
  obtain ⟨z, hz, hz'⟩ := Multiset.mem_map.1 h3
  exact hcon r z (by rwa [norm_sub_rev]) ((mem_roots_fixedPoly hn _ _).1 hz) (sub_eq_zero.1 hz')

/-- **The multipliers of all fixed points are tied together**: the sum of `1 / (λ - 1)` over the
fixed points of an iterate is zero. -/
theorem sum_inv_multiplier {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ∉ tangent n) :
    ∃ s : Finset ℂ, s.card = 2 ^ n ∧ (∀ z, z ∈ s ↔ orbit c n z = z) ∧
      ∑ z ∈ s, (deriv (orbit c n) z - 1)⁻¹ = 0 := by
  classical
  set p := (fixedPoly n).map (evalRingHom c) with hp
  have hpm : p.Monic := (fixedPoly_monic hn).1.map _
  have hpd : p.natDegree = 2 ^ n := by
    rw [hp, (fixedPoly_monic hn).1.natDegree_map, (fixedPoly_monic hn).2]
  have hmem := mem_roots_fixedPoly hn c
  rw [← hp] at hmem
  have hder : ∀ z ∈ p.roots, (derivative p).eval z ≠ 0 := fun z hz h => by
    rw [hp, eval_derivative_fixedPoly, sub_eq_zero] at h
    exact hc ⟨z, (hmem z).1 hz, h⟩
  have hnd : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_contra h
    push Not at h
    have hz : z ∈ p.roots := Multiset.count_pos.1 (by omega)
    rw [count_roots] at h
    exact hder z hz ((one_lt_rootMultiplicity_iff_isRoot hpm.ne_zero).1 h).2
  set s := p.roots.toFinset with hs
  have hsv : s.val = p.roots := by rw [hs, Multiset.toFinset_val, hnd.dedup]
  have hcard : s.card = 2 ^ n := by
    rw [Finset.card_def, hsv, ← hpd]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hnod : Lagrange.nodal s id = p := by
    rw [Lagrange.nodal_eq]
    have h1 := (IsAlgClosed.splits p).eq_prod_roots_of_monic hpm
    conv_rhs => rw [h1, ← hsv]
    rfl
  have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow hn.ne'
  refine ⟨s, hcard, fun z => by rw [hs, Multiset.mem_toFinset]; exact hmem z, ?_⟩
  have h3 := Lagrange.coeff_eq_sum (s := s) (v := id) (P := (1 : ℂ[X])) (injOn_id _) (by
    rw [degree_one, hcard]; exact_mod_cast (by omega : 0 < 2 ^ n))
  rw [hcard, coeff_one, if_neg (by omega)] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h4 := Lagrange.eval_nodal_derivative_eval_node_eq (s := s) (v := id) hz
  rw [hnod, hp] at h4
  simp only [id] at h4
  rw [eval_derivative_fixedPoly] at h4
  rw [h4, Lagrange.eval_nodal, eval_one, one_div]
  rfl

end Polynomial

/-- **A slightly repelling point near a satellite root forces an attracting cycle.** -/
theorem exists_attracting_of_near_one {n : ℕ} (hn : 0 < n) {c y : ℂ} (hc : c ∉ tangent n)
    (hfix : orbit c n y = y) {t : ℝ} (ht : 0 < t) (ht' : t < 2 / 2 ^ n)
    (hl : deriv (orbit c n) y = 1 + t) : ∃ z, orbit c n z = z ∧ ‖deriv (orbit c n) z‖ < 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨s, h1, h2, h3⟩ := sum_inv_multiplier hn hc
  have hy : y ∈ s := (h2 y).2 hfix
  have h4 : ∀ z ∈ s.erase y, -(1 / 2 : ℝ) ≤ ((deriv (orbit c n) z - 1)⁻¹).re := by
    intro z hz
    have hz' := (h2 z).1 (Finset.mem_of_mem_erase hz)
    set m := deriv (orbit c n) z with hm
    have k1 : m - 1 ≠ 0 := sub_ne_zero.2 fun h => hc ⟨z, hz', h⟩
    have k2 := hcon z hz'
    have k3 : 0 < Complex.normSq (m - 1) := Complex.normSq_pos.2 k1
    rw [Complex.inv_re, le_div_iff₀ k3]
    have k4 : 1 ≤ Complex.normSq m := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith
    rw [Complex.normSq_apply] at k4 ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have h5 := congrArg Complex.re h3
  rw [Complex.re_sum, ← Finset.add_sum_erase s _ hy, hl, Complex.zero_re] at h5
  have h6 := Finset.card_nsmul_le_sum (s.erase y) _ _ h4
  rw [Finset.card_erase_of_mem hy, h1, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_two_pow)] at h6
  have h7 : (((1 : ℂ) + t - 1)⁻¹).re = t⁻¹ := by
    rw [add_sub_cancel_left, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [h7] at h5
  push_cast at h6
  rw [lt_div_iff₀ (by positivity)] at ht'
  have h8 : (2 : ℝ) ^ n / 2 < t⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) ht, inv_div, lt_div_iff₀ (by positivity)]; exact ht'
  linarith

/-- The multiplier of a periodic point varies continuously, as long as it is not one. -/
theorem exists_motion {n : ℕ} {c₀ z₀ : ℂ} (hfix : orbit c₀ n z₀ = z₀)
    (hd : deriv (orbit c₀ n) z₀ ≠ 1) :
    ∃ ζ : ℂ → ℂ, ζ c₀ = z₀ ∧ ContinuousAt ζ c₀ ∧ (∀ᶠ c in 𝓝 c₀, orbit c n (ζ c) = ζ c) ∧
      Tendsto (fun c => deriv (orbit c n) (ζ c)) (𝓝 c₀) (𝓝 (deriv (orbit c₀ n) z₀)) := by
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
  refine ⟨ζ, h1, h2.continuousAt, ?_, ?_⟩
  · filter_upwards [h3] with c hc
    rw [e1] at hc; exact hc
  · have := (continuous_deriv_orbit n).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds h2.continuousAt.tendsto)
    rw [h1] at this
    exact this


/-- The parameters for which some fixed point of `f_c^n` is attracting. -/
def Attr (n : ℕ) : Set ℂ :=
  {c | ‖c‖ < 3 ∧ ∃ z, orbit c n z = z ∧ ‖deriv (orbit c n) z‖ < 1}

theorem attr_subset_bounded {n : ℕ} (hn : 0 < n) : Attr n ⊆ bounded := by
  rintro c ⟨hc, z, hz, hl⟩
  exact mem_bounded_of_attracting hc.le hn hz hl

/-- An attracting point stays attracting, with a uniform bound. -/
theorem attracting_persists {n : ℕ} {c₀ z₀ : ℂ} (hc : ‖c₀‖ < 3) (hfix : orbit c₀ n z₀ = z₀)
    {κ : ℝ} (hκ : κ ≤ 1) (hl : ‖deriv (orbit c₀ n) z₀‖ < κ) :
    ∀ᶠ c in 𝓝 c₀, ‖c‖ < 3 ∧ ∃ z, orbit c n z = z ∧ ‖deriv (orbit c n) z‖ < κ := by
  obtain ⟨ζ, -, -, h1, h2⟩ := exists_motion hfix (fun h => by
    rw [h, norm_one] at hl; linarith)
  filter_upwards [h1, h2.norm.eventually_lt_const hl, continuous_norm.continuousAt.eventually_lt_const hc]
    with c k1 k2 k3 using ⟨k3, ζ c, k1, k2⟩

theorem isOpen_attr (n : ℕ) : IsOpen (Attr n) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro c ⟨hc, z, hz, hl⟩
  exact attracting_persists hc hz le_rfl hl

/-- Limits of parameters with prescribed multipliers. -/
theorem limit_param {n : ℕ} (hn : 0 < n) {c z X : ℕ → ℂ} {X₀ : ℂ} (hc : ∀ j, ‖c j‖ ≤ 3)
    (hfix : ∀ j, orbit (c j) n (z j) = z j) (hd : ∀ j, deriv (orbit (c j) n) (z j) = X j)
    (hX : Tendsto X atTop (𝓝 X₀)) :
    ∃ (c₀ z₀ : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (c ∘ φ) atTop (𝓝 c₀) ∧
      orbit c₀ n z₀ = z₀ ∧ deriv (orbit c₀ n) z₀ = X₀ := by
  have hz : ∀ j, ‖z j‖ ≤ 3 := fun j => by
    have := norm_periodic_le hn (hfix j) (s := 2) (by norm_num) ((hc j).trans (by norm_num))
    linarith
  obtain ⟨⟨c₀, z₀⟩, -, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : ℂ) 3).prod
    (isCompact_closedBall (0 : ℂ) 3)).tendsto_subseq (x := fun j => (c j, z j)) fun j =>
      ⟨mem_closedBall_zero_iff.2 (hc j), mem_closedBall_zero_iff.2 (hz j)⟩
  have h1 : Tendsto (c ∘ φ) atTop (𝓝 c₀) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (z ∘ φ) atTop (𝓝 z₀) := (continuous_snd.tendsto _).comp hlim
  refine ⟨c₀, z₀, φ, hφ, h1, ?_, ?_⟩
  · have h3 := ((contDiff_orbit n).continuous.tendsto (c₀, z₀)).comp hlim
    refine tendsto_nhds_unique h3 (h2.congr fun j => ?_)
    exact (hfix (φ j)).symm
  · have h3 := ((continuous_deriv_orbit n).tendsto (c₀, z₀)).comp hlim
    refine tendsto_nhds_unique h3 ((hX.comp hφ.tendsto_atTop).congr fun j => ?_)
    exact (hd (φ j)).symm

theorem not_mem_bounded_three : (3 : ℂ) ∉ bounded := fun h => by
  have h1 := CutpointSeparation.norm_le_two
    ((Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape 3).2 h)
  norm_num at h1

theorem multiplierPoly_three_ne {n : ℕ} (hn : 0 < n) {X : ℂ} (hX : ‖X‖ < 1) :
    (multiplierPoly n X).eval 3 ≠ 0 := by
  intro h
  rw [eval_multiplierPoly_roots hn, Multiset.prod_eq_zero_iff] at h
  obtain ⟨z, hz, hz'⟩ := Multiset.mem_map.1 h
  refine not_mem_bounded_three (mem_bounded_of_attracting (by norm_num) hn
    ((mem_roots_fixedPoly hn _ _).1 hz) ?_)
  rw [sub_eq_zero.1 hz']; exact hX

/-- **On a component of attracting parameters the multiplier takes every value in the unit disc.** -/
theorem exists_multiplier_in_component {n : ℕ} (hn : 0 < n) {c₁ : ℂ} (hc₁ : c₁ ∈ Attr n) {X : ℂ}
    (hX : ‖X‖ < 1) : ∃ c ∈ connectedComponentIn (Attr n) c₁, ∃ z, orbit c n z = z ∧
      deriv (orbit c n) z = X := by
  set H := connectedComponentIn (Attr n) c₁ with hH
  have hHo : IsOpen H := (isOpen_attr n).connectedComponentIn
  have hHs : H ⊆ Attr n := connectedComponentIn_subset _ _
  set T : Set ℂ := {X | ‖X‖ < 1 ∧ ∃ c ∈ H, ∃ z, orbit c n z = z ∧ deriv (orbit c n) z = X} with hT
  have hTo : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro Y ⟨hY, c, hcH, z, hz, hd⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hHo c hcH
    have h1 := exists_near_multiplier hn hz hd (multiplierPoly_three_ne hn hY) hε
    filter_upwards [h1, continuous_norm.continuousAt.eventually_lt_const hY]
      with Z ⟨c', z', k1, k2, k3⟩ k4
    exact ⟨k4, c', hball (mem_ball_iff_norm.2 k1), z', k2, k3⟩
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ T := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hTo ?_ ?_
    · obtain ⟨h1, z, h2, h3⟩ := hc₁
      exact ⟨_, mem_ball_zero_iff.2 h3, h3, c₁, mem_connectedComponentIn ⟨h1, z, h2, h3⟩, z, h2, rfl⟩
    · rintro Y ⟨hY, hY1⟩
      rw [mem_ball_zero_iff] at hY1
      obtain ⟨X, hXT, hXY⟩ := mem_closure_iff_seq_limit.1 hY
      choose c hcH z hz hd using fun j => (hXT j).2
      obtain ⟨c₀, z₀, φ, -, k1, k2, k3⟩ := limit_param hn (fun j => (hHs (hcH j)).1.le) hz hd hXY
      have hcl : c₀ ∈ closure H := mem_closure_of_tendsto k1 (Eventually.of_forall fun j => hcH _)
      have h2 : ‖c₀‖ ≤ 2 := by
        have h3 : closure H ⊆ bounded := closure_minimal (hHs.trans (attr_subset_bounded hn))
          (isClosed_eq parameterEscape_continuous continuous_const)
        exact CutpointSeparation.norm_le_two
          ((Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape c₀).2 (h3 hcl))
      have hcA : c₀ ∈ Attr n := ⟨by linarith, z₀, k2, by rw [k3]; exact hY1⟩
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hcl _ (isOpen_attr n).connectedComponentIn
        (mem_connectedComponentIn hcA)
      have he : H = connectedComponentIn (Attr n) c₀ :=
        (connectedComponentIn_eq hw').trans (connectedComponentIn_eq hw).symm
      exact ⟨hY1, c₀, by rw [he]; exact mem_connectedComponentIn hcA, z₀, k2, k3⟩
  exact (hsub (mem_ball_zero_iff.2 hX)).2

theorem closure_component_subset {n : ℕ} (hn : 0 < n) (c₁ : ℂ) :
    closure (connectedComponentIn (Attr n) c₁) ⊆ bounded :=
  closure_minimal ((connectedComponentIn_subset _ _).trans (attr_subset_bounded hn))
    (isClosed_eq parameterEscape_continuous continuous_const)

theorem norm_le_two_of_bounded {c : ℂ} (hc : c ∈ bounded) : ‖c‖ ≤ 2 :=
  CutpointSeparation.norm_le_two ((Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape c).2 hc)

/-- The boundary realizes the multipliers of modulus one. -/
theorem exists_multiplier_in_closure {n : ℕ} (hn : 0 < n) {c₁ : ℂ} (hc₁ : c₁ ∈ Attr n) {X : ℂ}
    (hX : ‖X‖ = 1) : ∃ c ∈ closure (connectedComponentIn (Attr n) c₁), ∃ z, orbit c n z = z ∧
      deriv (orbit c n) z = X := by
  set a : ℕ → ℝ := fun j => 1 - 1 / (j + 1 : ℝ) with ha
  have ha1 : ∀ j, 0 ≤ a j ∧ a j < 1 := fun j => by
    have h1 : (0 : ℝ) < j + 1 := by positivity
    have h2 : 1 / (j + 1 : ℝ) ≤ 1 := by rw [div_le_one h1]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have h3 : 0 < 1 / (j + 1 : ℝ) := by positivity
    simp only [ha]; constructor <;> linarith
  have hlim : Tendsto (fun j => (a j : ℂ) * X) atTop (𝓝 X) := by
    have h1 : Tendsto a atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const X
    simpa using h2
  choose c hcH z hz hd using fun j => exists_multiplier_in_component hn hc₁ (X := (a j : ℂ) * X) (by
    rw [norm_mul, hX, mul_one, Complex.norm_real, Real.norm_of_nonneg (ha1 j).1]; exact (ha1 j).2)
  obtain ⟨c₀, z₀, φ, -, k1, k2, k3⟩ := limit_param hn
    (fun j => (connectedComponentIn_subset _ _ (hcH j)).1.le) hz hd hlim
  exact ⟨c₀, mem_closure_of_tendsto k1 (Eventually.of_forall fun j => hcH _), z₀, k2, k3⟩

/-- **A parameter with an attracting cycle has no fixed point of multiplier one, for any iterate.** -/
theorem attr_disjoint_tangent {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Disjoint (Attr n) (tangent m) := by
  refine disjoint_left.2 ?_
  rintro c ⟨hc, z, hz, hl⟩ ⟨w, hw, hd⟩
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hl
  have hκ0 : 0 < κ := (norm_nonneg _).trans_lt hκ1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (attracting_persists hc hz hκ2.le hκ1)
  have h1 := exists_near_multiplier hm hw hd (x₁ := 0) (fun h => by
    have := one_le_eval_multiplierPoly_zero hm (ω := 1) norm_one
    rw [h, norm_zero] at this; linarith) hε
  have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have := Complex.continuous_ofReal.tendsto 1
    rw [Complex.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℝ => s ^ n) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_pow n).tendsto (1 : ℝ)
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨c', w', k1, k2, k3⟩, k4, k5⟩ := ((h2.eventually h1).and
    ((h3.eventually_const_lt hκ2).and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)))).exists
  obtain ⟨m1, z', m2, m3⟩ := hball (y := c') (by rw [dist_eq_norm]; exact k1)
  have hN : 0 < n * m := Nat.mul_pos hn hm
  have f1 : orbit c' (n * m) z' = z' := orbit_mul_of_fixed m2 m
  have f2 : orbit c' (n * m) w' = w' := by rw [mul_comm]; exact orbit_mul_of_fixed k2 n
  have g1 : deriv (orbit c' (n * m)) z' = deriv (orbit c' n) z' ^ m := deriv_orbit_mul_of_fixed m2 m
  have g2 : deriv (orbit c' (n * m)) w' = (s : ℂ) ^ n := by
    rw [mul_comm, deriv_orbit_mul_of_fixed k2, k3]
  have l1 : ‖deriv (orbit c' (n * m)) z'‖ < κ := by
    rw [g1, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (m3.trans hκ2).le hm.ne').trans_lt m3
  have l2 : ‖deriv (orbit c' (n * m)) w'‖ = s ^ n := by
    rw [g2, norm_pow, Complex.norm_real, Real.norm_of_nonneg k5.1.le]
  have := attracting_unique m1.le hN f1 f2 (l1.trans hκ2)
    (by rw [l2]; exact pow_lt_one₀ k5.1.le k5.2 hn.ne')
  rw [this, l2] at l1
  linarith

end AttractingParameters
