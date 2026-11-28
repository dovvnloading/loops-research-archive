import ThreeReturnShrinkingPhysical
import ThreeReturnEstimates
import GlobalCrestEstimates

/-!
The limiting three-return has four nonnegative squared roots. This yields
an exact angular minimum on every centered circle, not an absolute
Rouche error that remains positive at the critical endpoint.
-/

namespace ThreeReturnShrinkingModel

open Set Function Metric
open LimitingCrest LimitingCrestQuadraticReturn NearTwoTip
open GlobalCrestEstimates ThreeReturnEstimates
open CollarCapacityLower
open scoped ENNReal NNReal Topology

noncomputable section

private theorem q_sub_factor (k v s : ℝ) (he : k*s^2 = 1-v) (z : ℂ) :
    complexMap k z - (v : ℂ) =
      -(k : ℂ)*(z-(s : ℂ))*(z+(s : ℂ)) := by
  have heC : (k : ℂ)*(s : ℂ)^2 = 1-(v : ℂ) := by exact_mod_cast he
  unfold complexMap
  linear_combination -heC

private theorem q_sub_square {k : ℝ} (hk : 0 < k) (v : ℝ) (z : ℂ) :
    complexMap k z - (v : ℂ) =
      -(k : ℂ)*(z^2-(((1-v)/k : ℝ) : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold complexMap
  push_cast
  field_simp [hkC]
  <;> ring

/-- The exact model return has all its zeros on the real axis, in four
signed pairs. This is the mechanism behind its sharp circle barrier. -/
theorem model_four_squared_roots {k : ℝ} (hk : k ∈ Icc (179/100 : ℝ) (9/5)) :
    ∃ a b d e : ℝ, a ∈ Icc 0 2 ∧ b ∈ Icc 0 2 ∧
      d ∈ Icc 0 2 ∧ e ∈ Icc 0 2 ∧ ∀ z : ℂ,
      ((complexMap k)^[3]) z =
        -(k : ℂ)^7*(z^2-(a : ℂ))*(z^2-(b : ℂ))*
          (z^2-(d : ℂ))*(z^2-(e : ℂ)) := by
  have hk0 : 0 < k := by linarith [hk.1]
  let u := Real.sqrt (1/k)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = 1/k := Real.sq_sqrt (by positivity)
  have hu2le : u^2 ≤ (3/4 : ℝ)^2 := by
    rw [hu2]
    apply (div_le_iff₀ hk0).mpr
    nlinarith only [hk.1]
  have hu : u ≤ 3/4 := by
    by_contra! hh
    have h := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3/4) hh
    nlinarith only [h, hu2le]
  let v := Real.sqrt ((1-u)/k)
  let w := Real.sqrt ((1+u)/k)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hv2 : v^2 = (1-u)/k := Real.sq_sqrt (div_nonneg (by linarith) hk0.le)
  have hw2 : w^2 = (1+u)/k := Real.sq_sqrt (div_nonneg (by linarith) hk0.le)
  have hv2le : v^2 ≤ 1 := by
    rw [hv2]
    apply (div_le_iff₀ hk0).mpr
    linarith only [hk.1, hu0]
  have hw2le : w^2 ≤ 1 := by
    rw [hw2]
    apply (div_le_iff₀ hk0).mpr
    linarith only [hk.1, hu]
  have hv : v ≤ 1 := by
    by_contra! hh
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hh, hv2le]
  have hw : w ≤ 1 := by
    by_contra! hh
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hh, hw2le]
  have huEq : k*u^2 = 1-0 := by rw [hu2]; field_simp [hk0.ne']
  have hvEq : k*v^2 = 1-u := by rw [hv2]; field_simp [hk0.ne']
  have hwEq : k*w^2 = 1-(-u) := by rw [hw2]; field_simp [hk0.ne'] <;> ring
  have hbox {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (1-x)/k ∈ Icc (0 : ℝ) 2 := by
    refine ⟨div_nonneg (by linarith [hx.2]) hk0.le, ?_⟩
    apply (div_le_iff₀ hk0).mpr
    linarith only [hx.1,hk.1]
  refine ⟨(1-v)/k, (1-(-v))/k, (1-w)/k, (1-(-w))/k,
    hbox ⟨by linarith, hv⟩, hbox ⟨by linarith, by linarith⟩,
    hbox ⟨by linarith, hw⟩, hbox ⟨by linarith, by linarith⟩, ?_⟩
  intro z
  let Q := complexMap k
  have h0 : Q (Q (Q z)) = -(k : ℂ)*(Q (Q z)-(u : ℂ))*(Q (Q z)+(u : ℂ)) := by
    simpa only [Q,Complex.ofReal_zero,sub_zero] using q_sub_factor k 0 u huEq (Q (Q z))
  have h1 : Q (Q z)-(u : ℂ) = -(k : ℂ)*(Q z-(v : ℂ))*(Q z+(v : ℂ)) :=
    q_sub_factor k u v hvEq (Q z)
  have h2 : Q (Q z)+(u : ℂ) = -(k : ℂ)*(Q z-(w : ℂ))*(Q z+(w : ℂ)) := by
    simpa only [Complex.ofReal_neg,sub_neg_eq_add] using q_sub_factor k (-u) w hwEq (Q z)
  have h3 := q_sub_square hk0 v z
  have h4 : Q z+(v : ℂ) = -(k : ℂ)*(z^2-(((1-(-v))/k : ℝ) : ℂ)) := by
    simpa only [Q,Complex.ofReal_neg,sub_neg_eq_add] using q_sub_square hk0 (-v) z
  have h5 := q_sub_square hk0 w z
  have h6 : Q z+(w : ℂ) = -(k : ℂ)*(z^2-(((1-(-w))/k : ℝ) : ℂ)) := by
    simpa only [Q,Complex.ofReal_neg,sub_neg_eq_add] using q_sub_square hk0 (-w) z
  change Q (Q (Q z)) = _
  change Q z-(v : ℂ) = _ at h3
  change Q z-(w : ℂ) = _ at h5
  rw [h0,h1,h2,h3,h4,h5,h6]
  ring

private theorem squared_root_circle_min {R a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : ‖z‖ = R) : ‖(R : ℂ)^2-(a : ℂ)‖ ≤ ‖z^2-(a : ℂ)‖ := by
  have h1 := norm_le_norm_sub_add (z^2) (a : ℂ)
  have h2 := norm_le_norm_sub_add (a : ℂ) (z^2)
  rw [norm_sub_rev (a : ℂ) (z^2)] at h2
  rw [norm_pow,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at h1 h2
  rw [← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- At every radius, the exact model's minimum modulus on the circle
occurs at its real endpoint. The result is not a constant-error estimate. -/
theorem model_circle_minimum {k R : ℝ} (hk : k ∈ Icc (179/100 : ℝ) (9/5))
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖((complexMap k)^[3]) (R : ℂ)‖ ≤ ‖((complexMap k)^[3]) z‖ := by
  obtain ⟨a,b,d,e,ha,hb,hd,he,hfactor⟩ := model_four_squared_roots hk
  rw [hfactor (R : ℂ),hfactor z]
  simp only [norm_mul,norm_neg,norm_pow]
  have h1 := squared_root_circle_min ha.1 hz
  have h2 := squared_root_circle_min hb.1 hz
  have h3 := squared_root_circle_min hd.1 hz
  have h4 := squared_root_circle_min he.1 hz
  gcongr

/-- The real model return at the positive critical endpoint grows
strictly faster than the target radius on the needed central range. -/
theorem model_radial_expansion {k x y : ℝ} (hk : k ∈ Icc (179/100 : ℝ) (9/5))
    (hx : 117/1000 ≤ x) (hxy : x ≤ y) (hy : y ≤ 13/100) :
    2*(y-x) ≤ (((complexMap k)^[3]) (y : ℂ)).re -
      (((complexMap k)^[3]) (x : ℂ)).re := by
  let Q := fun u : ℝ => 1-k*u^2
  have hk0 : 0 ≤ k := by linarith [hk.1]
  have box {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 13/100) :
      Q t ∈ Icc (19/20 : ℝ) 1 ∧ Q (Q t) ≤ -3/5 := by
    have hs := pow_le_pow_left₀ ht0 ht 2
    have hprod := mul_le_mul hk.2 hs (sq_nonneg t) (by norm_num : (0:ℝ) ≤ 9/5)
    have hlow : 19/20 ≤ Q t := by dsimp [Q]; nlinarith only [hprod]
    have hhi : Q t ≤ 1 := by dsimp [Q]; nlinarith only [mul_nonneg hk0 (sq_nonneg t)]
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19/20) hlow 2
    have hm := mul_le_mul hk.1 hsq (by norm_num : (0:ℝ) ≤ (19/20)^2) hk0
    refine ⟨⟨hlow,hhi⟩,?_⟩
    change 1-k*(Q t)^2 ≤ -3/5
    nlinarith only [hm]
  have bx := box (by linarith) (hxy.trans hy)
  have by' := box (by linarith) hy
  have hk3 : (17/10 : ℝ)^3 ≤ k^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hk.1]) 3
  have hsum1 : 19/10 ≤ Q x+Q y := by linarith [bx.1.1,by'.1.1]
  have hsum2 : 6/5 ≤ -(Q (Q x)+Q (Q y)) := by linarith [bx.2,by'.2]
  have hmul : (11 : ℝ) ≤ k^3*(Q x+Q y)*(-(Q (Q x)+Q (Q y))) := by
    calc
      _ ≤ (17/10 : ℝ)^3*(19/10)*(6/5) := by norm_num
      _ ≤ _ := by gcongr
  have hsq : 0 ≤ y^2-x^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (by linarith : 0 ≤ x) hxy 2)
  have hm := mul_le_mul_of_nonneg_right hmul hsq
  have hs := mul_le_mul_of_nonneg_right
    (show (234/1000 : ℝ) ≤ y+x by linarith) (sub_nonneg.mpr hxy)
  have hid : Q (Q (Q y))-Q (Q (Q x)) =
      (k^3*(Q x+Q y)*(-(Q (Q x)+Q (Q y))))*(y^2-x^2) := by
    dsimp [Q]
    ring
  have cast_model (t : ℝ) :
      ((complexMap k)^[3]) (t : ℂ) = (Q (Q (Q t)) : ℂ) := by
    simp only [iterate_succ_apply',iterate_zero,id_eq,complexMap,Q]
    push_cast
    rfl
  rw [cast_model y,cast_model x,Complex.ofReal_re,Complex.ofReal_re]
  have hreal : 2*(y-x) ≤ Q (Q (Q y))-Q (Q (Q x)) := by
    rw [hid]
    nlinarith only [hm,hs,sub_nonneg.mpr hxy]
  linarith only [hreal]

end
end ThreeReturnShrinkingModel
