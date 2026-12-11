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
    simpa only [q, Function.comp_def, id_eq, one_mul, mul_neg, neg_mul] using! he.const_mul (r : ℂ)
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

end
end PrimeEndEnergyBlindness
