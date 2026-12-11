import Mathlib

/-! A normalized exterior chart can lose a physical boundary mark even while its
coefficient trace energy vanishes. This file supplies the algebraic and analytic
core of the accompanying research packet; no quadratic realization is assumed. -/

open Complex Set Finset
open scoped BigOperators

namespace PrimeEndEnergyBlindness

noncomputable section

def alpha (n : ℕ) : ℝ := (n : ℝ)⁻¹
def radius (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ)^n
def chart (a r : ℝ) (w : ℂ) : ℂ := w * (1 - (r : ℂ)/w) ^ (a : ℂ)
def family (n : ℕ) := chart (alpha n) (radius n)
def lift (a r : ℝ) (u : ℂ) : ℂ := u + (a : ℂ) * Complex.log (1 - (r : ℂ) * Complex.exp (-u))
def q (r : ℝ) (u : ℂ) : ℂ := (r : ℂ) * Complex.exp (-u)
def slope (a r : ℝ) (u : ℂ) : ℂ := 1 + (a : ℂ) * (q r u / (1 - q r u))

theorem radius_bounds (n : ℕ) (hn : 0 < n) : 0 ≤ radius n ∧ radius n < 1 := by
  unfold radius
  constructor
  · have h : (1 / 2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have h : 0 < (1 / 2 : ℝ)^n := by positivity
    linarith

theorem alpha_bounds (n : ℕ) (hn : 0 < n) : 0 < alpha n ∧ alpha n ≤ 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  unfold alpha
  exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩

theorem family_rpow (n : ℕ) (hn : 0 < n) :
    (1 - radius n) ^ alpha n = (1 / 2 : ℝ) := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [radius, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ))]
  rw [alpha, mul_inv_cancel₀ h, Real.rpow_one]

theorem family_mark (n : ℕ) (hn : 0 < n) : family n 1 = (1/2 : ℂ) := by
  unfold family chart
  rw [div_one, one_mul]
  have hb : 1 - (radius n : ℂ) = ((1 - radius n : ℝ) : ℂ) := by push_cast; rfl
  rw [hb, ← Complex.ofReal_cpow (sub_nonneg.mpr (radius_bounds n hn).2.le), family_rpow n hn]
  norm_num

theorem q_norm_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u : ℂ} (hu : 0 ≤ u.re) : ‖q r u‖ < 1 := by
  rw [q, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
    Complex.norm_exp, Complex.neg_re]
  have h : Real.exp (-u.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    r * Real.exp (-u.re) ≤ r * 1 := mul_le_mul_of_nonneg_left h hr0
    _ < 1 := by simpa using hr1

theorem one_sub_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1-z).re := by
  have h := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem cayley_re_pos {z : ℂ} (hz : ‖z‖ < 1) :
    0 < ((1+z)/(1-z)).re := by
  have hsq : z.normSq < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hn : 1-z ≠ 0 := by
    intro h
    have hp := one_sub_re_pos hz
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hd := Complex.normSq_pos.mpr hn
  rw [Complex.div_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im, zero_add, zero_sub]
  rw [← add_div]
  apply div_pos _ hd
  rw [Complex.normSq_apply] at hsq
  nlinarith

theorem slope_re_pos {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {u : ℂ} (hu : 0 ≤ u.re) :
    0 < (slope a r u).re := by
  have hz := q_norm_lt_one hr0 hr1 hu
  have hp := cayley_re_pos hz
  have hn : 1-q r u ≠ 0 := by
    intro h
    have h' := one_sub_re_pos hz
    rw [h, Complex.zero_re] at h'
    exact (lt_irrefl 0) h'
  have he : (1+q r u)/(1-q r u) = 1 + 2 * (q r u/(1-q r u)) := by
    field_simp
    <;> ring
  rw [he] at hp
  simp [Complex.add_re, Complex.mul_re] at hp
  unfold slope
  simp [Complex.add_re, Complex.mul_re]
  have hm := mul_nonneg ha0 (show 0 ≤ 1 + 2 * (q r u / (1-q r u)).re by linarith)
  nlinarith

theorem lift_hasDerivAt (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u : ℂ} (hu : 0 ≤ u.re) : HasDerivAt (lift a r) (slope a r u) u := by
  have hq : HasDerivAt (q r) (-q r u) u := by
    have he := (Complex.hasDerivAt_exp (-u)).comp u ((hasDerivAt_id u).neg)
    change HasDerivAt (fun y : ℂ => (r:ℂ) * Complex.exp (-y)) (-(q r u)) u
    simpa only [q, Function.comp_def, id_eq, one_mul, mul_one, mul_neg, neg_mul] using! he.const_mul (r : ℂ)
  have hs : 1-q r u ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (one_sub_re_pos (q_norm_lt_one hr0 hr1 hu))
  have hl := (hq.const_sub (1 : ℂ)).clog hs
  change HasDerivAt (fun y : ℂ => y + (a:ℂ) * Complex.log (1-q r y)) (slope a r u) u
  simpa only [slope, id_eq, neg_neg, Pi.add_apply, Function.comp_def] using!
    (hasDerivAt_id u).add (hl.const_mul (a : ℂ))

theorem halfplane_inj_of_positive_real_derivative {G D : ℂ → ℂ}
    (hG : ∀ z : ℂ, 0 ≤ z.re → HasDerivAt G (D z) z)
    (hD : ∀ z : ℂ, 0 ≤ z.re → 0 < (D z).re) :
    InjOn G {z : ℂ | 0 ≤ z.re} := by
  intro z hz w hw heq
  change 0 ≤ z.re at hz
  change 0 ≤ w.re at hw
  by_contra hzw
  have hn : z-w ≠ 0 := sub_ne_zero.mpr hzw
  let p (s : ℝ) : ℂ := w + (s:ℂ)*(z-w)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ (p s).re := by
    simp only [p, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
    have h₁ := mul_nonneg hs.1 hz
    have h₂ := mul_nonneg (sub_nonneg.mpr hs.2) hw
    nlinarith
  let ψ (s : ℝ) : ℝ := ((G (p s)-G w)/(z-w)).re
  have hψ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt ψ (D (p s)).re s := by
    have hd := ((hG (p s) (hp s hs)).comp (s:ℂ)
      (((hasDerivAt_id (s:ℂ)).mul_const (z-w)).const_add w)).sub_const (G w)
    have hq := hd.div_const (z-w)
    have hc : HasDerivAt (fun x : ℂ => (G (w+x*(z-w))-G w)/(z-w))
        (D (p s)) (s:ℂ) := by
      simpa only [Function.comp_def, id_eq, one_mul, mul_div_cancel_right₀ _ hn] using! hq
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc.comp_ofReal
  have hm : StrictMonoOn ψ (Icc (0:ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (hψ s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [(hψ s (interior_subset hs)).deriv]
        exact hD (p s) (hp s (interior_subset hs)))
  have hlt := hm (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1)
    (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) (by norm_num)
  have he : w+(1:ℂ)*(z-w) = z := by ring
  simpa [ψ, p, he, heq] using hlt

theorem lift_injOn {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : InjOn (lift a r) {z : ℂ | 0 ≤ z.re} :=
  halfplane_inj_of_positive_real_derivative
    (fun _ h => lift_hasDerivAt a hr0 hr1 h)
    (fun _ h => slope_re_pos ha0 ha1 hr0 hr1 h)

theorem chart_exp (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u : ℂ} (hu : 0 ≤ u.re) : chart a r (Complex.exp u) = Complex.exp (lift a r u) := by
  have hn : 1-q r u ≠ 0 := by
    intro h
    have hp := one_sub_re_pos (q_norm_lt_one hr0 hr1 hu)
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have he : (r:ℂ) / Complex.exp u = q r u := by
    simp [q, div_eq_mul_inv, Complex.exp_neg]
  rw [chart, he, Complex.cpow_def_of_ne_zero hn, lift, Complex.exp_add]
  simp [q, mul_comm]

theorem chart_injOn {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : InjOn (chart a r) {w : ℂ | 1 ≤ ‖w‖} := by
  intro w hw z hz heq
  change 1 ≤ ‖w‖ at hw
  change 1 ≤ ‖z‖ at hz
  have hwn : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  have hzn : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  let u := Complex.log w
  let v := Complex.log z
  have hu : 0 ≤ u.re := by simpa [u, Complex.log_re] using Real.log_nonneg hw
  have hv : 0 ≤ v.re := by simpa [v, Complex.log_re] using Real.log_nonneg hz
  have hwu : Complex.exp u = w := Complex.exp_log hwn
  have hzv : Complex.exp v = z := Complex.exp_log hzn
  have he : Complex.exp (lift a r u) = Complex.exp (lift a r v) := by
    rw [← chart_exp a hr0 hr1 hu, ← chart_exp a hr0 hr1 hv, hwu, hzv, heq]
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  let P : ℂ := (k:ℂ) * (2 * (Real.pi:ℂ) * I)
  have hp : P.re = 0 := by simp [P, Complex.mul_re, Complex.mul_im]
  have hep : Complex.exp P = 1 := Complex.exp_int_mul_two_pi_mul_I k
  have hvp : 0 ≤ (v+P).re := by simpa [Complex.add_re, hp] using hv
  have hper : lift a r (v+P) = lift a r v + P := by
    have hneg : Complex.exp (-P) = 1 := by rw [Complex.exp_neg, hep, inv_one]
    simp only [lift, neg_add_rev, Complex.exp_add, hneg, one_mul]
    ring
  have hsame : lift a r u = lift a r (v+P) := by rw [hper]; exact hk
  have huv := lift_injOn ha0 ha1 hr0 hr1 hu hvp hsame
  calc
    w = Complex.exp u := hwu.symm
    _ = Complex.exp (v+P) := congrArg Complex.exp huv
    _ = z := by rw [Complex.exp_add, hep, mul_one, hzv]

theorem family_injOn (n : ℕ) (hn : 0 < n) :
    InjOn (family n) {w : ℂ | 1 ≤ ‖w‖} :=
  chart_injOn (alpha_bounds n hn).1.le (alpha_bounds n hn).2
    (radius_bounds n hn).1 (radius_bounds n hn).2

-- k indexes the coefficient of w^(-k), rather than the binomial index k+1.
def loss (a : ℝ) (k : ℕ) : ℝ := -(-1 : ℝ)^(k+1) * Ring.choose a (k+1)
def mass (a r : ℝ) (k : ℕ) : ℝ := loss a k * r^(k+1)

theorem choose_step (a : ℝ) (k : ℕ) :
    (k+1 : ℝ) * Ring.choose a (k+1) = Ring.choose a k * (a-k) := by
  have h := Ring.choose_smul_choose a (n := k+1) (k := k) (Nat.le_succ k)
  simpa [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ] using h

theorem loss_zero (a : ℝ) : loss a 0 = a := by simp [loss]

theorem loss_step (a : ℝ) (k : ℕ) :
    (k+2 : ℝ) * loss a (k+1) = ((k+1 : ℝ)-a) * loss a k := by
  have h := choose_step a (k+1)
  push_cast at h
  unfold loss
  rw [pow_succ (-1:ℝ) (k+1)]
  linear_combination (-1:ℝ)^(k+1) * h

theorem loss_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    0 ≤ loss a k ∧ (k+1 : ℝ) * loss a k ≤ a := by
  induction k with
  | zero => simp [loss_zero, ha0]
  | succ k ih =>
    have h := loss_step a k
    have hpos : 0 < (k+2 : ℝ) := by positivity
    have hfac : 0 ≤ (k+1:ℝ)-a := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hl : 0 ≤ loss a (k+1) := by
      apply nonneg_of_mul_nonneg_left _ hpos
      rw [mul_comm, h]
      exact mul_nonneg hfac ih.1
    refine ⟨hl, ?_⟩
    push_cast
    calc
      ((k:ℝ)+1+1)*loss a (k+1) = ((k+1:ℝ)-a)*loss a k := by convert h using 1 <;> ring
      _ ≤ (k+1:ℝ)*loss a k := mul_le_mul_of_nonneg_right (by linarith) ih.1
      _ ≤ a := ih.2

theorem mass_bounds {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ mass a r k ∧ (k+1:ℝ)*mass a r k ≤ a := by
  obtain ⟨hl, hb⟩ := loss_bounds ha0 ha1 k
  have hp : r^(k+1) ≤ 1 := pow_le_one₀ hr0 hr1
  have hn : 0 ≤ r^(k+1) := pow_nonneg hr0 _
  refine ⟨mul_nonneg hl hn, ?_⟩
  unfold mass
  calc
    (k+1:ℝ)*(loss a k*r^(k+1)) = ((k+1:ℝ)*loss a k)*r^(k+1) := by ring
    _ ≤ a * 1 := mul_le_mul hb hp hn ha0
    _ = a := mul_one a

theorem mass_hasSum (a r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (mass a r) (1-(1-r)^a) := by
  have hm : (-r : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hm
  have h' : HasSum (fun j : ℕ => Ring.choose a j * (-r)^j) ((1-r)^a) := by
    simpa [binomialSeries, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sub_eq_add_neg, mul_comm] using h
  have ht := (hasSum_nat_add_iff' 1).mpr h'
  have ht' : HasSum (fun j : ℕ => Ring.choose a (j+1) * (-r)^(j+1)) ((1-r)^a-1) := by
    simpa using ht
  have hfun : (fun j : ℕ => -(Ring.choose a (j+1) * (-r)^(j+1))) = mass a r := by
    funext j
    unfold mass loss
    rw [show -r = (-1:ℝ)*r by ring, mul_pow]
    ring
  rw [show 1-(1-r)^a = -((1-r)^a-1) by ring, ← hfun]
  exact ht'.neg

theorem finite_energy_bound {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ range N, (k:ℝ)*(mass a r k)^2 ≤ a * (1-(1-r)^a) := by
  have hs := mass_hasSum a r hr0 hr1
  have hb (k : ℕ) := mass_bounds ha0 ha1 hr0 hr1.le k
  have hmass : ∑ k ∈ range N, mass a r k ≤ 1-(1-r)^a := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun k _ => (hb k).1)
  calc
    _ ≤ ∑ k ∈ range N, a * mass a r k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : (k:ℝ)*mass a r k ≤ a := by nlinarith [(hb k).1, (hb k).2]
      calc
        (k:ℝ)*(mass a r k)^2 = ((k:ℝ)*mass a r k)*mass a r k := by ring
        _ ≤ a * mass a r k := mul_le_mul_of_nonneg_right hkm (hb k).1
    _ = a * ∑ k ∈ range N, mass a r k := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass ha0

theorem family_mass (n : ℕ) (hn : 0 < n) :
    HasSum (mass (alpha n) (radius n)) (1/2 : ℝ) := by
  have h := mass_hasSum (alpha n) (radius n) (radius_bounds n hn).1 (radius_bounds n hn).2
  rw [family_rpow n hn] at h
  convert h using 1 <;> norm_num

theorem family_energy (n : ℕ) (hn : 0 < n) (N : ℕ) :
    ∑ k ∈ range N, (k:ℝ)*(mass (alpha n) (radius n) k)^2 ≤ (alpha n)/2 := by
  have h := finite_energy_bound (alpha_bounds n hn).1.le (alpha_bounds n hn).2
    (radius_bounds n hn).1 (radius_bounds n hn).2 N
  rw [family_rpow n hn] at h
  linarith

theorem weighted_block_bound (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) (b : ℕ → ℝ) :
    (∑ k ∈ s, |b k|)^2 ≤
      (∑ k ∈ s, (k:ℝ)*(b k)^2) * (∑ k ∈ s, (k:ℝ)⁻¹) := by
  let f (k : ℕ) : ℝ := Real.sqrt k * |b k|
  let g (k : ℕ) : ℝ := (Real.sqrt k)⁻¹
  have hfg : ∑ k ∈ s, f k * g k = ∑ k ∈ s, |b k| := by
    apply Finset.sum_congr rfl
    intro k hk
    have hp : Real.sqrt (k:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hs k hk))
    simp only [f, g]
    field_simp
  have hf : ∑ k ∈ s, (f k)^2 = ∑ k ∈ s, (k:ℝ)*(b k)^2 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [f, mul_pow, Real.sq_sqrt, sq_abs]
  have hg : ∑ k ∈ s, (g k)^2 = ∑ k ∈ s, (k:ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [g, inv_pow, Real.sq_sqrt]
  rw [← hfg, ← hf, ← hg]
  exact Finset.sum_mul_sq_le_sq_mul_sq s f g

theorem fixed_band_mass_bound (n : ℕ) (hn : 0 < n) (N : ℕ) :
    ∑ k ∈ range N, mass (alpha n) (radius n) k ≤ (N:ℝ)*alpha n := by
  have hb (k : ℕ) := mass_bounds (alpha_bounds n hn).1.le
    (alpha_bounds n hn).2 (radius_bounds n hn).1 (radius_bounds n hn).2.le k
  calc
    _ ≤ ∑ k ∈ range N, alpha n := by
      apply Finset.sum_le_sum
      intro k hk
      nlinarith [(hb k).1, (hb k).2, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hb k).1]
    _ = _ := by simp

/-! ## Quantitative spectral/physical clock correspondence

For nonnegative coefficients with (k+1)b_k ≤ a, Abel damping at
t = 1 - 1/N is uniformly within a of the sharp cutoff. The actual
binomial family has an exact Abel sum, so this yields an all-cutoff
dyadic law without a Tauberian limiting hypothesis. -/

def partialMass (a r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, mass a r k

theorem mass_damp (a r t : ℝ) (k : ℕ) :
    mass a (r*t) k = mass a r k * t^(k+1) := by
  unfold mass
  rw [mul_pow]
  ring

theorem power_loss_le {t : ℝ} (ht0 : 0 ≤ t) (j : ℕ) :
    1-t^j ≤ (j:ℝ)*(1-t) := by
  have h := one_add_mul_sub_le_pow (a := t) (by linarith : -1 ≤ t) j
  linarith

/-- An all-cutoff estimate, with the geometric damping chosen so that
N(1-t)=1. The upper/lower errors do not grow with N. -/
theorem abel_cutoff {a r t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {N : ℕ} (hN : 0 < N) (hc : (N:ℝ)*(1-t)=1) :
    |partialMass a r N - (1-(1-r*t)^a)| ≤ a := by
  have hrt0 : 0 ≤ r*t := mul_nonneg hr0 ht0
  have hrt1 : r*t < 1 := (mul_le_of_le_one_right hr0 ht1.le).trans_lt hr1
  have hNreal : (0:ℝ) < N := by exact_mod_cast hN
  let A : ℝ := 1-(1-r*t)^a
  have hA : HasSum (mass a (r*t)) A := mass_hasSum a (r*t) hrt0 hrt1
  have hb (k : ℕ) := mass_bounds ha0 ha1 hr0 hr1.le k
  have hd (k : ℕ) := mass_bounds ha0 ha1 hrt0 hrt1.le k
  have hsum : partialMass a (r*t) N ≤ A := by
    unfold partialMass
    rw [← hA.tsum_eq]
    exact hA.summable.sum_le_tsum _ (fun k _ => (hd k).1)
  have hlow (k : ℕ) : mass a r k - mass a (r*t) k ≤ a*(1-t) := by
    rw [mass_damp]
    have hp := power_loss_le ht0 (k+1)
    push_cast at hp
    calc
      mass a r k - mass a r k * t^(k+1) =
          mass a r k * (1-t^(k+1)) := by ring
      _ ≤ mass a r k * (((k:ℝ)+1)*(1-t)) :=
          mul_le_mul_of_nonneg_left hp (hb k).1
      _ = (((k:ℝ)+1)*mass a r k)*(1-t) := by ring
      _ ≤ a*(1-t) := mul_le_mul_of_nonneg_right (hb k).2 (by linarith)
  have hlowSum : partialMass a r N - partialMass a (r*t) N ≤ a := by
    unfold partialMass
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ range N, a*(1-t) := Finset.sum_le_sum (fun k _ => hlow k)
      _ = a := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc
          (N:ℝ)*(a*(1-t)) = a*((N:ℝ)*(1-t)) := by ring
          _ = a := by rw [hc, mul_one]
  have hpart : partialMass a (r*t) N ≤ partialMass a r N := by
    unfold partialMass
    apply Finset.sum_le_sum
    intro k hk
    rw [mass_damp]
    exact mul_le_of_le_one_right (hb k).1 (pow_le_one₀ ht0 ht1.le)
  have htail : HasSum (fun k : ℕ => mass a (r*t) (k+N))
      (A-partialMass a (r*t) N) := (hasSum_nat_add_iff' N).mpr hA
  have hgeo : HasSum (fun k : ℕ => (a/(N:ℝ))*t^k)
      ((a/(N:ℝ))*(1-t)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (show ‖t‖ < 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1)).mul_left _
  have hcompare (k : ℕ) :
      mass a (r*t) (k+N) ≤ (a/(N:ℝ))*t^k := by
    rw [mass_damp]
    have hbn : mass a r (k+N) ≤ a/(N:ℝ) := by
      apply (le_div_iff₀ hNreal).2
      have hh := (hb (k+N)).2
      push_cast at hh
      have hle : (N:ℝ) ≤ (k:ℝ)+(N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hm := mul_le_mul_of_nonneg_right hle (hb (k+N)).1
      nlinarith
    have ht : t^(k+N+1) ≤ t^k :=
      pow_le_pow_of_le_one ht0 ht1.le (by omega)
    exact mul_le_mul hbn ht (pow_nonneg ht0 _) (div_nonneg ha0 hNreal.le)
  have hgval : (a/(N:ℝ))*(1-t)⁻¹ = a := by
    have he : (N:ℝ) ≠ 0 := hNreal.ne'
    have htne : 1-t ≠ 0 := by linarith
    field_simp
    nlinarith [hc]
  have htailBound : A-partialMass a (r*t) N ≤ a := by
    calc
      A-partialMass a (r*t) N = ∑' k : ℕ, mass a (r*t) (k+N) := htail.tsum_eq.symm
      _ ≤ ∑' k : ℕ, (a/(N:ℝ))*t^k := htail.summable.tsum_le_tsum hcompare hgeo.summable
      _ = a := hgeo.tsum_eq.trans hgval
  change |partialMass a r N - A| ≤ a
  rw [abs_le]
  constructor <;> linarith

theorem dyadic_damping_clock (m : ℕ) :
    ((2^m : ℕ):ℝ)*(1-radius m)=1 := by
  rw [radius, sub_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

theorem dyadic_abel_cutoff (n m : ℕ) (hn : 0 < n) :
    |partialMass (alpha n) (radius n) (2^m) -
      (1-(1-radius n*radius m)^alpha n)| ≤ alpha n := by
  have hm : 0 ≤ radius m ∧ radius m < 1 := by
    cases m with
    | zero => norm_num [radius]
    | succ m => exact radius_bounds _ (by omega)
  exact abel_cutoff (alpha_bounds n hn).1.le (alpha_bounds n hn).2
    (radius_bounds n hn).1 (radius_bounds n hn).2 hm.1 hm.2
    (by positivity) (dyadic_damping_clock m)

def clockValue (n m : ℕ) : ℝ := ((1/2:ℝ)^(min n m))^alpha n

theorem two_root_upper (n : ℕ) (hn : 0 < n) :
    (2:ℝ)^alpha n ≤ 1+alpha n := by
  have ha := alpha_bounds n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : (n:ℝ)*alpha n = 1 := by unfold alpha; exact mul_inv_cancel₀ hn0
  have hb := one_add_mul_le_pow (a := alpha n) (by linarith [ha.1] : -2 ≤ alpha n) n
  rw [hm] at hb
  have hb' : (2:ℝ) ≤ (1+alpha n)^n := by linarith
  have he : ((1+alpha n)^n)^alpha n = 1+alpha n := by
    rw [← Real.rpow_natCast_mul (by linarith [ha.1] : 0 ≤ 1+alpha n), hm, Real.rpow_one]
  exact (Real.rpow_le_rpow (by norm_num) hb' ha.1.le).trans_eq he

theorem dyadic_base_squeeze (n m : ℕ) :
    (1/2:ℝ)^(min n m) ≤ 1-radius n*radius m ∧
    1-radius n*radius m ≤ 2*(1/2:ℝ)^(min n m) := by
  let x : ℝ := (1/2:ℝ)^n
  let y : ℝ := (1/2:ℝ)^m
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hxy0 := mul_nonneg hx0 hy0
  have hxyx := mul_le_of_le_one_right hx0 hy1
  have hxyy := mul_le_of_le_one_left hy0 hx1
  change (1/2:ℝ)^(min n m) ≤ 1-(1-x)*(1-y) ∧
    1-(1-x)*(1-y) ≤ 2*(1/2:ℝ)^(min n m)
  rcases le_total n m with h | h
  · rw [min_eq_left h]
    change x ≤ 1-(1-x)*(1-y) ∧ 1-(1-x)*(1-y) ≤ 2*x
    have hyx : y ≤ x := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    constructor <;> nlinarith
  · rw [min_eq_right h]
    change y ≤ 1-(1-x)*(1-y) ∧ 1-(1-x)*(1-y) ≤ 2*y
    have hxy : x ≤ y := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    constructor <;> nlinarith

/-- Uniform dyadic spectral law: at every resolution m, the absolute
coefficient-mass error is at most 2/n, even for m much larger than n. -/
theorem spectral_clock (n m : ℕ) (hn : 0 < n) :
    |partialMass (alpha n) (radius n) (2^m) - (1-clockValue n m)| ≤
      2*alpha n := by
  have ha := alpha_bounds n hn
  let D : ℝ := (1/2:ℝ)^(min n m)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hD1 : D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcl0 : 0 ≤ D^alpha n := Real.rpow_nonneg hD0 _
  have hcl1 : D^alpha n ≤ 1 := Real.rpow_le_one hD0 hD1 ha.1.le
  have hbase := dyadic_base_squeeze n m
  have hlo : D^alpha n ≤ (1-radius n*radius m)^alpha n :=
    Real.rpow_le_rpow hD0 hbase.1 ha.1.le
  have hup : (1-radius n*radius m)^alpha n ≤ (2*D)^alpha n :=
    Real.rpow_le_rpow (hD0.trans hbase.1) hbase.2 ha.1.le
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hD0] at hup
  have hmul := mul_le_mul_of_nonneg_right (two_root_upper n hn) hcl0
  have hsmall := mul_le_mul_of_nonneg_left hcl1 ha.1.le
  have hdiff : (1-radius n*radius m)^alpha n - D^alpha n ≤ alpha n := by
    nlinarith
  have h := dyadic_abel_cutoff n m hn
  rw [abs_le] at h ⊢
  change - (2*alpha n) ≤ partialMass (alpha n) (radius n) (2^m) -
    (1-D^alpha n) ∧ partialMass (alpha n) (radius n) (2^m) -
    (1-D^alpha n) ≤ 2*alpha n
  constructor <;> linarith [h.1,h.2]

/-- The actual radial physical readout at an exterior point (not a
formal coefficient model) is the complement of the Abel sum. -/
theorem radial_readout (a r t : ℝ) (ht : 0 < t) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (ht1 : t ≤ 1) :
    (t:ℂ)*chart a r ((t:ℂ)⁻¹) = (((1-r*t)^a : ℝ):ℂ) := by
  have htn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb : 0 ≤ 1-r*t := by
    have h := mul_le_of_le_one_right hr0 ht1
    linarith
  unfold chart
  rw [← mul_assoc, mul_inv_cancel₀ htn, one_mul, div_inv_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hb]

theorem radial_spectral_comparison (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    |partialMass (alpha n) (radius n) (2^m) -
      (1-((radius m:ℂ)*family n ((radius m:ℂ)⁻¹)).re)| ≤ alpha n := by
  have ht : 0 < radius m := by
    unfold radius
    have hh : (1/2:ℝ)^m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hm.ne'
    linarith
  rw [family, radial_readout _ _ _ ht (radius_bounds n hn).1
    (radius_bounds n hn).2 (radius_bounds m hm).2.le, Complex.ofReal_re]
  exact dyadic_abel_cutoff n m hn


/-! ## An exact conservation law for the genuine trace energy -/

def survival (a r : ℝ) (N : ℕ) : ℝ := 1-partialMass a r N
def pulse (a r : ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)*mass a r k
def defect (a r : ℝ) (k : ℕ) : ℝ := a*survival a r k-pulse a r k
def traceEnergy (a r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (k:ℝ)*(mass a r k)^2
def squareMass (a r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (mass a r k)^2
def driftCharge (a r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, defect a r k*mass a r k

theorem survival_succ (a r : ℝ) (k : ℕ) :
    survival a r (k+1) = survival a r k-mass a r k := by
  simp only [survival, partialMass, Finset.sum_range_succ]
  ring

theorem pulse_zero (a r : ℝ) : pulse a r 0 = a*r := by
  simp [pulse,mass,loss_zero]

theorem pulse_succ (a r : ℝ) (k : ℕ) :
    pulse a r (k+1) = r*(pulse a r k-a*mass a r k) := by
  unfold pulse mass
  push_cast
  have h := loss_step a k
  rw [pow_succ r (k+1)]
  linear_combination (r*r^(k+1))*h

theorem defect_succ (a r : ℝ) (k : ℕ) :
    defect a r (k+1) =
      defect a r k+(1-r)*(pulse a r k-a*mass a r k) := by
  simp only [defect,survival_succ,pulse_succ]
  ring

theorem pulse_minus_bounds {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ pulse a r k-a*mass a r k ∧ pulse a r k-a*mass a r k ≤ a := by
  have h := mass_bounds ha0 ha1 hr0 hr1 k
  have hcoef : 0 ≤ (k:ℝ)+1-a := by linarith [Nat.cast_nonneg (α := ℝ) k]
  constructor
  · unfold pulse
    nlinarith [mul_nonneg hcoef h.1]
  · unfold pulse
    nlinarith [mul_nonneg ha0 h.1]

/-- The loss of coefficient recurrence caused by radial damping is
nonnegative and bounded linearly in the number of coefficients. -/
theorem defect_bounds {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ defect a r k ∧ defect a r k ≤ a*((k:ℝ)+1)*(1-r) := by
  induction k with
  | zero =>
    simp only [defect,pulse_zero,survival,partialMass,Finset.range_zero,
      Finset.sum_empty,sub_zero,mul_one,Nat.cast_zero,zero_add]
    constructor <;> nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hr1)]
  | succ k ih =>
    have h := pulse_minus_bounds ha0 ha1 hr0 hr1 k
    rw [defect_succ]
    push_cast
    have h₁ := mul_nonneg (sub_nonneg.mpr hr1) h.1
    have h₂ := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hr1)
    constructor <;> nlinarith [ih.1, ih.2]

/-- Exact finite conservation identity, with no asymptotic assumptions.
The two corrections have a definite sign for the admissible family. -/
theorem energy_balance (a r : ℝ) (N : ℕ) :
    traceEnergy a r N =
      a/2*(1-(survival a r N)^2)-(1-a/2)*squareMass a r N-driftCharge a r N := by
  induction N with
  | zero => simp [traceEnergy,survival,partialMass,squareMass,driftCharge]
  | succ N ih =>
    simp only [traceEnergy,squareMass,driftCharge,Finset.sum_range_succ] at ih ⊢
    rw [survival_succ]
    unfold defect pulse at ih ⊢
    linear_combination ih

theorem reciprocal_square_step (k : ℕ) :
    (((k:ℝ)+2)⁻¹)^2 ≤ ((k:ℝ)+1)⁻¹-((k:ℝ)+2)⁻¹ := by
  have h1 : 0 < (k:ℝ)+1 := by positivity
  have h2 : 0 < (k:ℝ)+2 := by positivity
  have hle : ((k:ℝ)+2)⁻¹ ≤ ((k:ℝ)+1)⁻¹ :=
    inv_le_inv₀ h2 h1 |>.2 (by linarith)
  have hprod := mul_le_mul_of_nonneg_right hle (show 0 ≤ ((k:ℝ)+2)⁻¹ by positivity)
  have he : ((k:ℝ)+1)⁻¹*((k:ℝ)+2)⁻¹ =
      ((k:ℝ)+1)⁻¹-((k:ℝ)+2)⁻¹ := by
    field_simp
    <;> ring
  rw [he] at hprod
  nlinarith

theorem reciprocal_square_sum_succ (N : ℕ) :
    (∑ k ∈ range (N+1), (((k:ℝ)+1)⁻¹)^2) ≤ 2-((N:ℝ)+1)⁻¹ := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show N.succ+1 = (N+1)+1 by rfl,Finset.sum_range_succ]
    push_cast
    have h := reciprocal_square_step N
    have he : (N:ℝ)+1+1 = (N:ℝ)+2 := by ring
    rw [he]
    linarith

theorem reciprocal_square_sum (N : ℕ) :
    (∑ k ∈ range N, (((k:ℝ)+1)⁻¹)^2) ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ N =>
    exact (reciprocal_square_sum_succ N).trans (by linarith [inv_nonneg.mpr (show 0 ≤ (N:ℝ)+1 by positivity)])

theorem squareMass_bounds {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    0 ≤ squareMass a r N ∧ squareMass a r N ≤ 2*a^2 := by
  constructor
  · unfold squareMass
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · unfold squareMass
    calc
      _ ≤ ∑ k ∈ range N, a^2*(((k:ℝ)+1)⁻¹)^2 := by
        apply Finset.sum_le_sum
        intro k hk
        have h := mass_bounds ha0 ha1 hr0 hr1 k
        have hp : 0 < (k:ℝ)+1 := by positivity
        have hb : mass a r k ≤ a*((k:ℝ)+1)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using h.2)
        have hn : 0 ≤ a*((k:ℝ)+1)⁻¹ := by positivity
        have hsq := mul_le_mul hb hb h.1 hn
        nlinarith
      _ = a^2*(∑ k ∈ range N, (((k:ℝ)+1)⁻¹)^2) := by rw [Finset.mul_sum]
      _ ≤ 2*a^2 := by
        have h := mul_le_mul_of_nonneg_left (reciprocal_square_sum N) (sq_nonneg a)
        linarith

theorem driftCharge_bounds {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    0 ≤ driftCharge a r N ∧ driftCharge a r N ≤ a^2*(N:ℝ)*(1-r) := by
  constructor
  · unfold driftCharge
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (defect_bounds ha0 ha1 hr0 hr1 k).1 (mass_bounds ha0 ha1 hr0 hr1 k).1)
  · unfold driftCharge
    calc
      _ ≤ ∑ k ∈ range N, a^2*(1-r) := by
        apply Finset.sum_le_sum
        intro k hk
        have hb := mass_bounds ha0 ha1 hr0 hr1 k
        have hd := defect_bounds ha0 ha1 hr0 hr1 k
        have ha : 0 ≤ a*(1-r) := mul_nonneg ha0 (sub_nonneg.mpr hr1)
        calc
          defect a r k*mass a r k ≤ (a*((k:ℝ)+1)*(1-r))*mass a r k :=
            mul_le_mul_of_nonneg_right hd.2 hb.1
          _ = (a*(1-r))*(((k:ℝ)+1)*mass a r k) := by ring
          _ ≤ a^2*(1-r) := by
            have h := mul_le_mul_of_nonneg_left hb.2 ha
            nlinarith
      _ = _ := by simp [nsmul_eq_mul]; ring

theorem energy_interval {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    a/2*(1-(survival a r N)^2)-2*a^2-a^2*(N:ℝ)*(1-r) ≤ traceEnergy a r N ∧
    traceEnergy a r N ≤ a/2*(1-(survival a r N)^2) := by
  have hQ := squareMass_bounds ha0 ha1 hr0 hr1 N
  have hD := driftCharge_bounds ha0 ha1 hr0 hr1 N
  have hq0 : 0 ≤ (1-a/2)*squareMass a r N :=
    mul_nonneg (by linarith) hQ.1
  have hq1 : (1-a/2)*squareMass a r N ≤ 2*a^2 := by
    have h := mul_le_of_le_one_left hQ.1 (show 1-a/2 ≤ 1 by linarith)
    exact h.trans hQ.2
  rw [energy_balance]
  constructor <;> linarith [hD.1,hD.2]

theorem family_survival_bounds (n N : ℕ) (hn : 0 < n) :
    (1/2:ℝ) ≤ survival (alpha n) (radius n) N ∧
    survival (alpha n) (radius n) N ≤ 1 := by
  have h := family_mass n hn
  have hb (k : ℕ) := (mass_bounds (alpha_bounds n hn).1.le (alpha_bounds n hn).2
    (radius_bounds n hn).1 (radius_bounds n hn).2.le k).1
  have hle : partialMass (alpha n) (radius n) N ≤ 1/2 := by
    unfold partialMass
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum _ (fun k _ => hb k)
  have hp : 0 ≤ partialMass (alpha n) (radius n) N :=
    Finset.sum_nonneg (fun k _ => hb k)
  unfold survival
  constructor <;> linarith

/-- Sharp global bound: the earlier a/2 estimate improves to 3a/8. -/
theorem family_energy_sharp (n N : ℕ) (hn : 0 < n) :
    traceEnergy (alpha n) (radius n) N ≤ 3*alpha n/8 := by
  have ha := alpha_bounds n hn
  have hr := radius_bounds n hn
  have hs := family_survival_bounds n N hn
  have h := (energy_interval ha.1.le ha.2 hr.1 hr.2.le N).2
  have hsq : (1/4:ℝ) ≤ (survival (alpha n) (radius n) N)^2 := by
    nlinarith [hs.1]
  have hm := mul_le_mul_of_nonneg_left hsq ha.1.le
  nlinarith

theorem clockValue_bounds (n m : ℕ) (hn : 0 < n) :
    0 ≤ clockValue n m ∧ clockValue n m ≤ 1 := by
  have hd0 : 0 ≤ (1/2:ℝ)^(min n m) := by positivity
  have hd1 : (1/2:ℝ)^(min n m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨Real.rpow_nonneg hd0 _, Real.rpow_le_one hd0 hd1 (alpha_bounds n hn).1.le⟩

theorem clockValue_saturated (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    clockValue n m = (1/2:ℝ) := by
  unfold clockValue
  rw [min_eq_left hm]
  have h := family_rpow n hn
  rwa [radius,sub_sub_cancel] at h

theorem traceEnergy_mono (a r : ℝ) : Monotone (traceEnergy a r) := by
  intro N M h
  unfold traceEnergy
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
  intro k hk hkn
  positivity

theorem spectral_survival_clock (n m : ℕ) (hn : 0 < n) :
    |survival (alpha n) (radius n) (2^m)-clockValue n m| ≤ 2*alpha n := by
  have h := spectral_clock n m hn
  unfold survival
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1,h.2]

theorem energy_clock_prefix (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    |traceEnergy (alpha n) (radius n) (2^m) -
      alpha n/2*(1-(clockValue n m)^2)| ≤ 5*(alpha n)^2 := by
  let a := alpha n
  let r := radius n
  let N : ℕ := 2^m
  let S := survival a r N
  let C := clockValue n m
  have ha := alpha_bounds n hn
  have hr := radius_bounds n hn
  have hs : (1/2:ℝ) ≤ S ∧ S ≤ 1 := family_survival_bounds n N hn
  have hC : 0 ≤ C ∧ C ≤ 1 := clockValue_bounds n m hn
  have hdiff : |S-C| ≤ 2*a := spectral_survival_clock n m hn
  rw [abs_le] at hdiff
  have hsum0 : 0 ≤ S+C := by linarith [hs.1,hC.1]
  have hsum2 : S+C ≤ 2 := by linarith [hs.2,hC.2]
  have hL := mul_le_mul_of_nonneg_right hdiff.1 hsum0
  have hU := mul_le_mul_of_nonneg_right hdiff.2 hsum0
  have ha0 : 0 ≤ a := ha.1.le
  have hmul := mul_le_mul_of_nonneg_left hsum2 ha0
  have hsq : -(4*a) ≤ S^2-C^2 ∧ S^2-C^2 ≤ 4*a := by
    constructor <;> nlinarith
  have hsL := mul_le_mul_of_nonneg_left hsq.1 (show 0 ≤ a/2 by positivity)
  have hsU := mul_le_mul_of_nonneg_left hsq.2 (show 0 ≤ a/2 by positivity)
  have hN : (N:ℝ) ≤ ((2^n:ℕ):ℝ) := by
    exact_mod_cast (show (2:ℕ)^m ≤ 2^n by gcongr <;> norm_num)
  have hclock : (N:ℝ)*(1-r) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hr.2.le)
    exact h.trans_eq (dyadic_damping_clock n)
  have hcharge : a^2*(N:ℝ)*(1-r) ≤ a^2 := by
    have h := mul_le_mul_of_nonneg_left hclock (sq_nonneg a)
    nlinarith
  have hi := energy_interval ha0 ha.2 hr.1 hr.2.le N
  change |traceEnergy a r N-a/2*(1-C^2)| ≤ 5*a^2
  rw [abs_le]
  change a/2*(1-S^2)-2*a^2-a^2*(N:ℝ)*(1-r) ≤ traceEnergy a r N ∧
    traceEnergy a r N ≤ a/2*(1-S^2) at hi
  constructor <;> nlinarith [hi.1,hi.2]

/-- All-cutoff finite energy profile, implying the asymptotic constant
3/8 for n times the true homogeneous energy. -/
theorem energy_clock (n m : ℕ) (hn : 0 < n) :
    |traceEnergy (alpha n) (radius n) (2^m) -
      alpha n/2*(1-(clockValue n m)^2)| ≤ 5*(alpha n)^2 := by
  by_cases hm : m ≤ n
  · exact energy_clock_prefix n m hn hm
  · have hnm : n ≤ m := by omega
    have hprefix := energy_clock_prefix n n hn le_rfl
    rw [clockValue_saturated n n hn le_rfl, abs_le] at hprefix
    rw [clockValue_saturated n m hn hnm, abs_le]
    have hmono := traceEnergy_mono (alpha n) (radius n)
      (show (2:ℕ)^n ≤ 2^m by gcongr <;> norm_num)
    have hbound := family_energy_sharp n (2^m) hn
    have ha := alpha_bounds n hn
    constructor <;> nlinarith [hprefix.1,hprefix.2,sq_nonneg (alpha n)]

/-! ## A phase-independent Abel microscope

The preceding special family admits a stronger bound via positivity. The
following inequality works without positivity, univalence, or any alignment
of coefficient phases. Its energy uses the positive Fourier weights k+1
of the normalized physical coordinate readout. -/

theorem weighted_kernel_norm_sq {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    (c : ι → ℂ) (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, (h i:ℂ)*c i‖^2 ≤
      (∑ i ∈ s, w i*‖c i‖^2)*(∑ i ∈ s, (h i)^2/w i) := by
  let f (i : ι) : ℝ := Real.sqrt (w i)*‖c i‖
  let g (i : ι) : ℝ := |h i|/Real.sqrt (w i)
  have hf : ∑ i ∈ s, (f i)^2 = ∑ i ∈ s, w i*‖c i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [f,mul_pow,Real.sq_sqrt (hw i hi).le]
  have hg : ∑ i ∈ s, (g i)^2 = ∑ i ∈ s, (h i)^2/w i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [g,div_pow,sq_abs,Real.sq_sqrt (hw i hi).le]
  have hfg : ∑ i ∈ s, f i*g i = ∑ i ∈ s, |h i| * ‖c i‖ := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.2 (hw i hi)).ne'
    dsimp [f,g]
    field_simp
    <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s f g
  rw [hfg,hf,hg] at hCS
  have htriangle : ‖∑ i ∈ s, (h i:ℂ)*c i‖ ≤ ∑ i ∈ s, |h i| * ‖c i‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖(h i:ℂ)*c i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hnon : 0 ≤ ∑ i ∈ s, |h i| * ‖c i‖ :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hsq := mul_le_mul htriangle htriangle (norm_nonneg _) hnon
  exact (show ‖∑ i ∈ s, (h i:ℂ)*c i‖^2 ≤ (∑ i ∈ s, |h i| * ‖c i‖)^2 by
    nlinarith).trans hCS

theorem low_kernel_budget {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {N : ℕ} (hc : (N:ℝ)*(1-t)=1) :
    ∑ k ∈ range N, (1-t^(k+1))^2/((k:ℝ)+1) ≤ 1 := by
  calc
    _ ≤ ∑ k ∈ range N, (1-t) := by
      apply Finset.sum_le_sum
      intro k hk
      have hj : 0 < (k:ℝ)+1 := by positivity
      have hjN : (k:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
      have ht : 0 ≤ 1-t := by linarith
      have hx : 0 ≤ 1-t^(k+1) := sub_nonneg.mpr (pow_le_one₀ ht0 ht1.le)
      have hp := power_loss_le ht0 (k+1)
      push_cast at hp
      have hb : ((k:ℝ)+1)*(1-t) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hjN ht).trans_eq hc
      have hs := mul_le_mul hp hp hx (mul_nonneg hj.le ht)
      have hm := mul_le_mul_of_nonneg_right hb (mul_nonneg hj.le ht)
      apply (div_le_iff₀ hj).2
      nlinarith
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact hc

theorem high_kernel_budget {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {N : ℕ} (hN : 0 < N) (hc : (N:ℝ)*(1-t)=1) (M : ℕ) :
    ∑ k ∈ range M, (t^(k+N+1))^2/(((k+N:ℕ):ℝ)+1) ≤ 1 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hgeo : HasSum (fun k : ℕ => (1/(N:ℝ))*t^k)
      ((1/(N:ℝ))*(1-t)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (show ‖t‖ < 1 by
      rw [Real.norm_eq_abs,abs_of_nonneg ht0]; exact ht1)).mul_left _
  have hval : (1/(N:ℝ))*(1-t)⁻¹ = 1 := by
    have hn : (N:ℝ) ≠ 0 := hNr.ne'
    have ht : 1-t ≠ 0 := by linarith
    field_simp
    nlinarith [hc]
  calc
    _ ≤ ∑ k ∈ range M, (1/(N:ℝ))*t^k := by
      apply Finset.sum_le_sum
      intro k hk
      have hjN : (N:ℝ) ≤ ((k+N:ℕ):ℝ)+1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hj : 0 < ((k+N:ℕ):ℝ)+1 := by positivity
      have hpow : t^(k+N+1) ≤ t^k :=
        pow_le_pow_of_le_one ht0 ht1.le (by omega)
      have hpow2 := mul_le_of_le_one_right (pow_nonneg ht0 (k+N+1))
        (pow_le_one₀ ht0 ht1.le : t^(k+N+1) ≤ 1)
      calc
        (t^(k+N+1))^2/(((k+N:ℕ):ℝ)+1) ≤ t^k/(((k+N:ℕ):ℝ)+1) :=
          div_le_div_of_nonneg_right (by nlinarith) hj.le
        _ ≤ t^k/(N:ℝ) := div_le_div_of_nonneg_left (pow_nonneg ht0 k) hNr hjN
        _ = (1/(N:ℝ))*t^k := by ring
    _ ≤ ∑' k : ℕ, (1/(N:ℝ))*t^k :=
      hgeo.summable.sum_le_tsum _ (fun _ _ => by positivity)
    _ = 1 := hgeo.tsum_eq.trans hval

/-- A sharp cutoff and geometric damping are uniformly close in physical
readout, with no sign or common-phase assumption on the coefficients. -/
theorem arbitrary_complex_abel_defect (c : ℕ → ℂ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {N : ℕ} (hN : 0 < N)
    (hc : (N:ℝ)*(1-t)=1) (M : ℕ) :
    ‖(∑ k ∈ range N, ((1-t^(k+1):ℝ):ℂ)*c k) -
      (∑ k ∈ range M, ((t^(k+N+1):ℝ):ℂ)*c (k+N))‖^2 ≤
      2*((∑ k ∈ range N, ((k:ℝ)+1)*‖c k‖^2) +
         (∑ k ∈ range M, (((k+N:ℕ):ℝ)+1)*‖c (k+N)‖^2)) := by
  let L : ℂ := ∑ k ∈ range N, ((1-t^(k+1):ℝ):ℂ)*c k
  let H : ℂ := ∑ k ∈ range M, ((t^(k+N+1):ℝ):ℂ)*c (k+N)
  let EL : ℝ := ∑ k ∈ range N, ((k:ℝ)+1)*‖c k‖^2
  let EH : ℝ := ∑ k ∈ range M, (((k+N:ℕ):ℝ)+1)*‖c (k+N)‖^2
  have hEL : 0 ≤ EL := Finset.sum_nonneg (fun _ _ => by positivity)
  have hEH : 0 ≤ EH := Finset.sum_nonneg (fun _ _ => by positivity)
  have hlow := weighted_kernel_norm_sq (range N) (fun k => (k:ℝ)+1)
    (fun k => 1-t^(k+1)) c (fun _ _ => by positivity)
  have hhigh := weighted_kernel_norm_sq (range M) (fun k => ((k+N:ℕ):ℝ)+1)
    (fun k => t^(k+N+1)) (fun k => c (k+N)) (fun _ _ => by positivity)
  have hL : ‖L‖^2 ≤ EL := hlow.trans
    (mul_le_of_le_one_right hEL (low_kernel_budget ht0 ht1 hc))
  have hH : ‖H‖^2 ≤ EH := hhigh.trans
    (mul_le_of_le_one_right hEH (high_kernel_budget ht0 ht1 hN hc M))
  have htri := norm_sub_le L H
  have hsq := mul_le_mul htri htri (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖L-H‖^2 ≤ 2*(EL+EH)
  nlinarith [sq_nonneg (‖L‖-‖H‖)]

/-- Infinite form, assuming the actual Abel and energy sums. These
hypotheses are automatically satisfied for an analytic boundary extension
with finite positive-frequency energy. -/
theorem complex_abel_limit (c : ℕ → ℂ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {N : ℕ} (hN : 0 < N)
    (hc : (N:ℝ)*(1-t)=1) {A : ℂ} {E : ℝ}
    (hA : HasSum (fun k : ℕ => ((t^(k+1):ℝ):ℂ)*c k) A)
    (hE : HasSum (fun k : ℕ => ((k:ℝ)+1)*‖c k‖^2) E) :
    ‖(∑ k ∈ range N, c k)-A‖^2 ≤ 2*E := by
  let L : ℂ := ∑ k ∈ range N, ((1-t^(k+1):ℝ):ℂ)*c k
  let B : ℂ := ∑ k ∈ range N, ((t^(k+1):ℝ):ℂ)*c k
  let EL : ℝ := ∑ k ∈ range N, ((k:ℝ)+1)*‖c k‖^2
  have htail : HasSum (fun k : ℕ => ((t^(k+N+1):ℝ):ℂ)*c (k+N)) (A-B) :=
    (hasSum_nat_add_iff' N).mpr hA
  have hEtail : HasSum (fun k : ℕ => (((k+N:ℕ):ℝ)+1)*‖c (k+N)‖^2) (E-EL) :=
    (hasSum_nat_add_iff' N).mpr hE
  have hfinite (M : ℕ) : ‖L-(∑ k ∈ range M, ((t^(k+N+1):ℝ):ℂ)*c (k+N))‖^2 ≤ 2*E := by
    have h := arbitrary_complex_abel_defect c ht0 ht1 hN hc M
    have ht : ∑ k ∈ range M, (((k+N:ℕ):ℝ)+1)*‖c (k+N)‖^2 ≤ E-EL := by
      rw [← hEtail.tsum_eq]
      exact hEtail.summable.sum_le_tsum _ (fun _ _ => by positivity)
    change ‖L-(∑ k ∈ range M, ((t^(k+N+1):ℝ):ℂ)*c (k+N))‖^2 ≤
      2*(EL+(∑ k ∈ range M, (((k+N:ℕ):ℝ)+1)*‖c (k+N)‖^2)) at h
    linarith
  have hlim : Filter.Tendsto
      (fun M : ℕ => ‖L-(∑ k ∈ range M, ((t^(k+N+1):ℝ):ℂ)*c (k+N))‖^2)
      Filter.atTop (nhds (‖L-(A-B)‖^2)) :=
    ((tendsto_const_nhds.sub htail.tendsto_sum_nat).norm.pow 2)
  have hbound := le_of_tendsto' hlim hfinite
  have hsplit : L = (∑ k ∈ range N, c k)-B := by
    unfold L B
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  have heq : L-(A-B) = (∑ k ∈ range N, c k)-A := by rw [hsplit]; ring
  rwa [heq] at hbound

end
end PrimeEndEnergyBlindness
