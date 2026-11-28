import ThreeReturnShrinkingStrip
import PhysicalCentralCarrier

/-!
The narrow strip is derived from the literal physical iterate, using
the real-coefficient quadratic recurrence rather than any model map.
-/

namespace ThreeReturnShrinkingPhysical

open Set Metric Function
open LimitingCrestQuadraticReturn NearTwoTip
open PhysicalCentralCarrier ActualThreeReturnNormalization ActualThreeReturnCylinders
open CollarExtremalLength CollarCapacityLower ThreeReturnShrinkingStrip
open scoped ENNReal NNReal Topology

noncomputable section

private theorem iterate_real' (c x : ℝ) (n : ℕ) :
    ((quadraticMap c)^[n]) (x : ℂ) =
      (((fun u : ℝ => u^2+c)^[n]) x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [quadraticMap, Complex.ofReal_add, Complex.ofReal_pow]

private theorem re_bound {u a y M : ℝ} (hM : 0 < M)
    (hy : |y| ≤ 1) (ha : |a-u| ≤ M*y^2) : |a| ≤ |u|+M := by
  have hy2 : y^2 ≤ 1 := by
    nlinarith only [sq_abs y, mul_self_le_mul_self (abs_nonneg y) hy]
  calc
    |a| = |(a-u)+u| := by rw [sub_add_cancel]
    _ ≤ |a-u|+|u| := abs_add_le _ _
    _ ≤ |u|+M := by
      nlinarith only [ha, mul_le_mul_of_nonneg_left hy2 hM.le]

private theorem re_square_bound {u a y M : ℝ} (hM : 0 < M)
    (hy : |y| ≤ 1) (ha : |a-u| ≤ M*y^2) :
    |a^2-u^2| ≤ (M*y^2)*(2*(|u|+M)) := by
  rw [show a^2-u^2 = (a-u)*(a+u) by ring, abs_mul]
  have hs : |a+u| ≤ 2*(|u|+M) := by
    have h := abs_add_le a u
    linarith only [h, re_bound hM hy ha, hM]
  exact mul_le_mul ha hs (abs_nonneg _) (by positivity)

private theorem im_square_bound {v y M : ℝ} (hM : 0 < M)
    (hv : |v| ≤ M*|y|) : v^2 ≤ M^2*y^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rwa [mul_pow, sq_abs, sq_abs] at h

/-- The real and imaginary parts of the actual iterate have different
orders in a vertical displacement from the real axis. -/
private theorem vertical_iterate_bounds (c x : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, |y| ≤ 1 →
      |(((quadraticMap c)^[n]) (horizontal y x)).re -
          ((fun u : ℝ => u^2+c)^[n]) x| ≤ M*y^2 ∧
      |(((quadraticMap c)^[n]) (horizontal y x)).im| ≤ M*|y| := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro y hy
    simp [horizontal, sq_nonneg]
  | succ n ih =>
    obtain ⟨M, hM, hbound⟩ := ih
    let u : ℝ := ((fun v : ℝ => v^2+c)^[n]) x
    let T : ℝ := |u|+M
    let N : ℝ := 2*T*M+M^2+1
    have hT : 0 < T := by dsimp [T]; positivity
    have hN : 0 < N := by dsimp [N]; positivity
    refine ⟨N, hN, ?_⟩
    intro y hy
    let z := ((quadraticMap c)^[n]) (horizontal y x)
    have hr : |z.re-u| ≤ M*y^2 := (hbound y hy).1
    have hi : |z.im| ≤ M*|y| := (hbound y hy).2
    have hzr : |z.re| ≤ T := re_bound hM hy hr
    have hsq : |z.re^2-u^2| ≤ (M*y^2)*(2*T) := re_square_bound hM hy hr
    have hisq : z.im^2 ≤ M^2*y^2 := im_square_bound hM hi
    have hreal : |z.re^2-z.im^2-u^2| ≤ N*y^2 := by
      rw [show z.re^2-z.im^2-u^2 = (z.re^2-u^2)+(-z.im^2) by ring]
      have h := abs_add_le (z.re^2-u^2) (-z.im^2)
      rw [abs_neg, abs_of_nonneg (sq_nonneg z.im)] at h
      dsimp [N]
      nlinarith only [h, hsq, hisq, sq_nonneg y]
    have himag : |2*z.re*z.im| ≤ N*|y| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h₁ : 2*|z.re| ≤ 2*T := by linarith only [hzr]
      have h₂ := mul_le_mul h₁ hi (abs_nonneg z.im) (by positivity : 0 ≤ 2*T)
      have h₃ : 2*T*M ≤ N := by dsimp [N]; nlinarith only [sq_nonneg M]
      have h₄ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg y)
      nlinarith only [h₂, h₄]
    simp only [iterate_succ_apply', quadraticMap, pow_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    change |z.re*z.re-z.im*z.im+c-(u*u+c)| ≤ N*y^2 ∧
      |z.re*z.im+z.im*z.re| ≤ N*|y|
    constructor
    · rw [show z.re*z.re-z.im*z.im+c-(u*u+c) = z.re^2-z.im^2-u^2 by ring]
      exact hreal
    · rw [show z.re*z.im+z.im*z.re = 2*z.re*z.im by ring]
      exact himag

/-- A real fixed point of the literal iterate has a quadratic, not
linear, increase in squared image norm along the vertical line. -/
theorem physical_vertical_norm_bound (c x : ℝ) (n : ℕ)
    (hfix : ((quadraticMap c)^[n]) (x : ℂ) = (x : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, |y| ≤ 1 →
      ‖((quadraticMap c)^[n]) (horizontal y x)‖^2 ≤ x^2+C*y^2 := by
  obtain ⟨M, hM, hbound⟩ := vertical_iterate_bounds c x n
  have hu : ((fun u : ℝ => u^2+c)^[n]) x = x :=
    Complex.ofReal_injective ((iterate_real' c x n).symm.trans hfix)
  refine ⟨2*(|x|+M)*M+M^2+1, by positivity, ?_⟩
  intro y hy
  let z := ((quadraticMap c)^[n]) (horizontal y x)
  have hr : |z.re-x| ≤ M*y^2 := by
    simpa only [hu] using (hbound y hy).1
  have hi : |z.im| ≤ M*|y| := (hbound y hy).2
  have hs := (le_abs_self (z.re^2-x^2)).trans (re_square_bound hM hy hr)
  have ht := im_square_bound hM hi
  change ‖z‖^2 ≤ _
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [hs, ht, sq_nonneg y]

/-- The physical radius is the actual sixth critical return. -/
def criticalRadius (c : ℝ) (p : ℕ) : ℝ := criticalValue c (6*p)

/-- The full pullback component, not an externally chosen neighborhood. -/
def shrinkingSource (c : ℝ) (p : ℕ) (R : ℝ) : Set ℂ :=
  connectedComponentIn (((quadraticMap c)^[3*p]) ⁻¹' ball 0 R) 0

private theorem radius_pos {p : ℕ} (hp : 17 ≤ p) {c : ℝ} (hc : ActualTip p c) :
    0 < criticalRadius c p := by
  unfold criticalRadius
  rw [critical_sixth_eq_scale hp hc]
  exact mul_pos hc.2.1 (centralRadius_pos hp hc)

private theorem radius_fixed {p : ℕ} (hp : 17 ≤ p) {c : ℝ} (hc : ActualTip p c) :
    ((quadraticMap c)^[3*p]) (criticalRadius c p : ℂ) = (criticalRadius c p : ℂ) := by
  have hpt := physicalPoint_neg_one hp hc
  have hm : centralMap c p (-1) = -1 :=
    (centralMap_even hp hc 1).trans (centralMap_one hp hc)
  have hsemi := physicalPoint_semiconj hp hc (-1)
  change physicalPoint c p (centralMap c p (-1)) =
    ((quadraticMap c)^[3*p]) (physicalPoint c p (-1)) at hsemi
  rw [hm, hpt] at hsemi
  exact hsemi.symm

private theorem real_carrier_mem {p : ℕ} (hp : 17 ≤ p) {c : ℝ}
    (hc : ActualTip p c) {R : ℝ} (hR : criticalRadius c p < R) :
    (criticalRadius c p : ℂ) ∈ shrinkingSource c p R := by
  let r := criticalRadius c p
  have hr : 0 < r := radius_pos hp hc
  have he : physicalInterval c p = Complex.ofReal '' Icc (-r) r := by
    rw [physicalInterval_eq hp hc, critical_third_eq_negative_scale hp hc,
      critical_sixth_eq_scale hp hc]
    dsimp [r, criticalRadius]
    rw [critical_sixth_eq_scale hp hc]
    congr 2 <;> ring
  have hpre : IsPreconnected (physicalInterval c p) := by
    rw [he]
    exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have h0 : (0 : ℂ) ∈ physicalInterval c p := by
    rw [he]
    exact ⟨0, ⟨by linarith, hr.le⟩, by simp⟩
  have hmem : (r : ℂ) ∈ physicalInterval c p := by
    rw [he]
    exact ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩
  have hsub : physicalInterval c p ⊆ ((quadraticMap c)^[3*p]) ⁻¹' ball 0 R := by
    intro z hz
    have hi := physical_interval_invariant hp hc hz
    rw [he] at hi
    obtain ⟨v, hv, hve⟩ := hi
    change ((quadraticMap c)^[3*p]) z ∈ ball 0 R
    rw [← hve, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hv).trans_lt hR
  exact (hpre.subset_connectedComponentIn h0 hsub) hmem

/-- The actual pullback contains a vertical section of height comparable
to the square root of the clearance, for every sufficiently close target
radius. The conclusion involves the exact connected component. -/
theorem physical_critical_strip {p : ℕ} (hp : 17 ≤ p) {c : ℝ}
    (hc : ActualTip p c) (B : ℝ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, criticalRadius c p < R →
      R < criticalRadius c p+ε →
      ∀ y ∈ Icc (-(B*(R-criticalRadius c p))) (B*(R-criticalRadius c p)),
        horizontal y (criticalRadius c p) ∈ shrinkingSource c p R := by
  let r := criticalRadius c p
  have hr : 0 < r := radius_pos hp hc
  obtain ⟨C, hC, hnorm⟩ := physical_vertical_norm_bound c r (3*p) (radius_fixed hp hc)
  let ε := min (1/B) (r/(C*B^2))
  have hCB : 0 < C*B^2 := by positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro R hR hnear
  let δ := R-r
  have hδ : 0 < δ := sub_pos.mpr hR
  have hδε : δ < ε := by dsimp [δ, r] at *; linarith only [hnear]
  have hδ₁ : δ ≤ 1/B := hδε.le.trans (min_le_left _ _)
  have hδ₂ : δ ≤ r/(C*B^2) := hδε.le.trans (min_le_right _ _)
  have hh : 0 < B*δ := mul_pos hB hδ
  have hh1 : B*δ ≤ 1 := by
    have h := (le_div_iff₀ hB).mp hδ₁
    nlinarith only [h]
  have hsmall := (le_div_iff₀ hCB).mp hδ₂
  let V : Set ℂ := (fun v : ℝ => horizontal v r) '' Icc (-(B*δ)) (B*δ)
  have hVconn : IsPreconnected V := by
    have hcont : Continuous (fun v : ℝ => horizontal v r) := by
      unfold horizontal
      fun_prop
    exact isPreconnected_Icc.image _ hcont.continuousOn
  have hVr : (r : ℂ) ∈ V := ⟨0, ⟨by linarith, hh.le⟩, by simp [horizontal]⟩
  have hVsub : V ⊆ ((quadraticMap c)^[3*p]) ⁻¹' ball 0 R := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : |y| ≤ B*δ := abs_le.mpr hy
    have hy2 := pow_le_pow_left₀ (abs_nonneg y) hy' 2
    rw [sq_abs, mul_pow] at hy2
    have hmul := mul_le_mul_of_nonneg_left hy2 hC.le
    have hmul' := mul_le_mul_of_nonneg_right hsmall hδ.le
    have hb := hnorm y (hy'.trans hh1)
    change ((quadraticMap c)^[3*p]) (horizontal y r) ∈ ball 0 R
    rw [mem_ball_zero_iff]
    have hRpos : 0 < R := hr.trans hR
    by_contra! hbad
    have hbad' := mul_self_le_mul_self hRpos.le hbad
    have hpos := mul_pos hr hδ
    have he : R = r+δ := by dsimp [δ]; ring
    rw [he] at hbad'
    nlinarith only [hmul, hmul', hb, hbad', hpos, sq_nonneg δ]
  have hrS := real_carrier_mem hp hc hR
  have hsub := hVconn.subset_connectedComponentIn hVr hVsub
  have heq : connectedComponentIn (((quadraticMap c)^[3*p]) ⁻¹' ball 0 R) (r : ℂ) =
      shrinkingSource c p R := connectedComponentIn_eq hrS
  rw [heq] at hsub
  intro y hy
  exact hsub ⟨y, hy, rfl⟩

/-- Degeneration alternative for the actual disk collars: for any
prescribed positive bound on two-modulus, all sufficiently close
admissible radii have at least that modulus. If compact containment fails,
the disk restriction is not a polynomial-like collar in the first place. -/
theorem physical_shrinking_modulus_obstruction {p : ℕ} (hp : 17 ≤ p) {c : ℝ}
    (hc : ActualTip p c) (B : ℝ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, criticalRadius c p < R →
      R < criticalRadius c p+ε →
      (closure (shrinkingSource c p R) ⊆ ball 0 R) →
      ENNReal.ofReal (2*B) ≤ curveModulus (closure (shrinkingSource c p R)) R ∧
      extremalLength (closure (shrinkingSource c p R)) R ≤ ENNReal.ofReal (1/(2*B)) := by
  obtain ⟨ε, hε, hstrip⟩ := physical_critical_strip hp hc B hB
  refine ⟨ε, hε, ?_⟩
  intro R hR hnear hinside
  let r := criticalRadius c p
  have hr : 0 < r := radius_pos hp hc
  have hh : 0 < B*(R-r) := mul_pos hB (sub_pos.mpr hR)
  have hK : IsCompact (closure (shrinkingSource c p R)) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure
      (hinside.trans ball_subset_closedBall)
  have hs : ∀ y ∈ Icc (-(B*(R-r))) (B*(R-r)),
      horizontal y r ∈ closure (shrinkingSource c p R) := by
    intro y hy
    apply subset_closure
    apply hstrip R hR hnear y
    exact hy
  have hm := strip_curveModulus_lower hK hinside hr.le hR hh hs
  have hel := strip_extremalLength_upper hK hinside hr.le hR hh hs
  have h₁ : 2*(B*(R-r))/(R-r) = 2*B := by
    field_simp [ne_of_gt (sub_pos.mpr hR)] <;> ring
  have h₂ : (R-r)/(2*(B*(R-r))) = 1/(2*B) := by
    field_simp [ne_of_gt (sub_pos.mpr hR), ne_of_gt hB] <;> ring
  rw [h₁] at hm
  rw [h₂] at hel
  exact ⟨hm, hel⟩

end
end ThreeReturnShrinkingPhysical
