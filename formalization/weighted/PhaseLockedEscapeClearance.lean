import PhaseLockedEscapeShells
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz

/-!
# Escape-clearance duality for actual quadratic parameter polynomials

The upper tangent bound uses only finite holomorphic logarithms of P_n,
the already formalized real escape-rate convergence, and Schwarz.
In particular no global Böttcher coordinate, local connectivity, or
unproved boundary regularity enters this half of the distance comparison.
-/

namespace PhaseLockedEscapeClearance
open Set Metric Filter QuadraticEscape PhaseLockedEscapeShells
open scoped Topology ComplexConjugate
noncomputable section

theorem P_entire (n : ℕ) : Differentiable ℂ (P n) :=
  fun c => (P_parameter_hasDerivAt n c).differentiableAt

theorem J_entire (n : ℕ) : Differentiable ℂ (J n) := by
  induction n with
  | zero => simpa [J] using (differentiable_const : Differentiable ℂ (fun _ : ℂ => (1:ℂ)))
  | succ n ih =>
    change Differentiable ℂ (fun c => 2*P n c*J n c+1)
    exact ((differentiable_const.mul (P_entire n)).mul ih).add_const 1

/-- A zero of any finite critical-value polynomial is an actual bounded
critical-orbit parameter. No density of such parameters is used. -/
theorem zero_P_zero_escape (n : ℕ) (c : ℂ) (h : P n c = 0) :
    parameterEscape c = 0 := by
  have he := escape_iterate c c n
  change escape c (P n c) = (2:ℝ)^n * parameterEscape c at he
  rw [h] at he
  have hp := parameterEscape_critical c
  have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num) _
  by_contra hn
  have hpos : 0 < parameterEscape c :=
    lt_of_le_of_ne (escape_nonneg c c) (Ne.symm hn)
  have hmul := mul_le_mul_of_nonneg_right hpow hpos.le
  linarith

/-- A holomorphic logarithm of the actual finite polynomial on any disk
on which the true escape rate is positive. Constructed by integrating
J_n/P_n and checking the exponential equation. -/
theorem polynomial_log_on_escape_disk (n : ℕ) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hout : ∀ z ∈ ball c r, 0 < parameterEscape z) :
    ∃ g : ℂ → ℂ, (∀ z ∈ ball c r, HasDerivAt g (J n z / P n z) z) ∧
      (∀ z ∈ ball c r, (g z).re = Real.log ‖P n z‖) := by
  have hne : ∀ z ∈ ball c r, P n z ≠ 0 := by
    intro z hz h
    exact (ne_of_gt (hout z hz)) (zero_P_zero_escape n z h)
  have hc : c ∈ ball c r := mem_ball_self hr
  have hd : DifferentiableOn ℂ (fun z => J n z/P n z) (ball c r) :=
    (J_entire n).differentiableOn.div (P_entire n).differentiableOn hne
  obtain ⟨g,hgc,hg⟩ := hd.isExactOn_ball.with_val_at c (Complex.log (P n c))
  let k : ℂ → ℂ := fun z => Complex.exp (-g z)*P n z
  have hk : ∀ z ∈ ball c r, HasDerivAt k 0 z := by
    intro z hz
    have h := ((Complex.hasDerivAt_exp (-g z)).comp z (hg z hz).neg).mul
      (P_parameter_hasDerivAt n z)
    change HasDerivAt (fun w => Complex.exp (-g w)*P n w)
      (Complex.exp (-g z)*(-(J n z/P n z))*P n z+Complex.exp (-g z)*J n z) z at h
    have hh : Complex.exp (-g z)*(-(J n z/P n z))*P n z+
        Complex.exp (-g z)*J n z = 0 := by
      field_simp [hne z hz]
      <;> ring
    rw [hh] at h
    exact h
  have hkc : k c = 1 := by
    dsimp [k]
    rw [hgc,Complex.exp_neg,Complex.exp_log (hne c hc),inv_mul_cancel₀ (hne c hc)]
  have heq : Set.EqOn k (fun _ => (1:ℂ)) (ball c r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
      differentiable_const.differentiableOn
      (fun z hz => by rw [(hk z hz).deriv,deriv_const]) hc hkc
  refine ⟨g,hg,?_⟩
  intro z hz
  have hh := heq hz
  change Complex.exp (-g z)*P n z = 1 at hh
  rw [Complex.exp_neg] at hh
  have hexp : P n z = Complex.exp (g z) := by
    apply (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero (g z))).mp at hh
    simpa using hh
  rw [hexp,Complex.norm_exp,Real.log_exp]

/-- A positive-real-part Schwarz estimate on a disk; the complex
difference is controlled, not just the real part. -/
theorem positive_real_part_half_disk (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hpos : ∀ z ∈ ball c r, 0 < (f z).re)
    (z : ℂ) (hz : z ∈ ball c (r/2)) :
    ‖f z-f c‖ ≤ 2*(f c).re := by
  have hc := mem_ball_self hr (x:=c)
  have hcenter := hpos c hc
  let a : ℂ := f c
  let T : ℂ → ℂ := fun w => (f w-a)/(f w+conj a)
  have hden : ∀ w ∈ ball c r, f w+conj a ≠ 0 := by
    intro w hw he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at hh
    change (f w).re+(f c).re = 0 at hh
    linarith [hpos w hw]
  have hT : DifferentiableOn ℂ T (ball c r) :=
    (hf.sub_const a).div (hf.add_const (conj a)) hden
  have hTc : T c = 0 := by simp [T,a]
  have hnorm : ∀ w ∈ ball c r, ‖T w‖ ≤ 1 := by
    intro w hw
    have hsq : ‖f w-a‖^2 ≤ ‖f w+conj a‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
      have hh : 0 ≤ (f w).re*a.re := mul_nonneg (hpos w hw).le hcenter.le
      nlinarith only [hh]
    have hn : ‖f w-a‖ ≤ ‖f w+conj a‖ :=
      le_of_sq_le_sq hsq (norm_nonneg _)
    change ‖(f w-a)/(f w+conj a)‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hden w hw))).mpr hn
  have hm : MapsTo T (ball c r) (closedBall (T c) 1) := by
    intro w hw
    rw [hTc,mem_closedBall,dist_zero_right]
    exact hnorm w hw
  have hzr : z ∈ ball c r := ball_subset_ball (by linarith) hz
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hT hm hzr
  rw [hTc,dist_zero_right] at hs
  have hz' : dist z c < r/2 := hz
  have hratio : ‖T z‖ ≤ 1/2 := by
    apply hs.trans
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ hr).mpr (by linarith)
  change ‖(f z-a)/(f z+conj a)‖ ≤ 1/2 at hratio
  rw [norm_div] at hratio
  have hineq := (div_le_iff₀ (norm_pos_iff.mpr (hden z hzr))).mp hratio
  have hidentity : f z+conj a = (f z-a)+(2*a.re:ℝ) := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  have htri : ‖f z+conj a‖ ≤ ‖f z-a‖+2*a.re := by
    rw [hidentity]
    have hh := norm_add_le (f z-a) ((2*a.re:ℝ):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*a.re)] at hh
    exact hh
  change ‖f z-a‖ ≤ 2*a.re
  linarith

theorem positive_real_part_harnack (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hpos : ∀ z ∈ ball c r, 0 < (f z).re)
    (z : ℂ) (hz : z ∈ ball c (r/2)) :
    (f z).re ≤ 3*(f c).re := by
  have h := positive_real_part_half_disk f c r hr hf hpos z hz
  have hh := Complex.re_le_norm (f z-f c)
  rw [Complex.sub_re] at hh
  linarith

/-- A derivative bound obtained from the same half-disk estimate.
No logarithm of an inverse branch is used in this statement. -/
theorem positive_real_part_derivative (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hpos : ∀ z ∈ ball c r, 0 < (f z).re) :
    r*‖deriv f c‖ ≤ 4*(f c).re := by
  have hm : MapsTo f (ball c (r/2)) (closedBall (f c) (2*(f c).re)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact positive_real_part_half_disk f c r hr hf hpos z hz
  have hd := Complex.norm_deriv_le_div_of_mapsTo_ball
    (hf.mono (ball_subset_ball (by linarith : r/2 ≤ r))) hm (by positivity : 0 < r/2)
  have hh := (le_div_iff₀ (by positivity : 0 < r/2)).mp hd
  linarith

/-- Harnack for the actual limiting parameter escape function, proved
by finite polynomial logarithms and the prior scalar convergence.
No harmonicity or global conformal uniformization is assumed. -/
theorem parameter_escape_harnack (c z : ℂ) (r : ℝ)
    (hr : 0 < r) (hout : ∀ w ∈ ball c r, 0 < parameterEscape w)
    (hz : z ∈ ball c (r/4)) :
    parameterEscape z ≤ 3*parameterEscape c := by
  let K := closedBall c (r/2)
  have hK : IsCompact K := isCompact_closedBall c _
  have hkc : c ∈ K := mem_closedBall_self (by positivity)
  have hsub : K ⊆ ball c r := by
    intro w hw
    exact mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith))
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn ⟨c,hkc⟩ parameterEscape_continuous.continuousOn
  have he : 0 < parameterEscape a := hout a (hsub ha)
  let C := ‖c‖+r
  obtain ⟨N,hN⟩ := escape_uniform C (parameterEscape a/2) (by positivity)
  have hlate (m : ℕ) (hm : N ≤ m) (w : ℂ) (hw : w ∈ K) : 1 < ‖P m w‖ := by
    have hwC : ‖w‖ ≤ C := by
      dsimp [C]
      have hh := norm_le_of_mem_closedBall hw
      linarith
    have herror := hN m hm w w hwC
    change |approx w w m-parameterEscape w| < parameterEscape a/2 at herror
    have hlow : parameterEscape a ≤ parameterEscape w := hmin hw
    have hap : 0 < approx w w m := by
      have hh := (abs_lt.mp herror).1
      linarith
    by_contra! hn
    have hs : size (P m w) = 1 := max_eq_left hn
    change 0 < weight m*Real.log (size (P m w)) at hap
    rw [hs,Real.log_one,mul_zero] at hap
    exact (lt_irrefl _ hap)
  have hlimz : Tendsto (approx z z) atTop (𝓝 (parameterEscape z)) :=
    escape_tendsto z z
  have hlimc : Tendsto (fun m => 3*approx c c m) atTop (𝓝 (3*parameterEscape c)) :=
    tendsto_const_nhds.mul (escape_tendsto c c)
  apply le_of_tendsto_of_tendsto hlimz hlimc
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨g,hg,hre⟩ := polynomial_log_on_escape_disk m c (r/2)
    (by positivity) (fun w hw => hout w (ball_subset_ball (by linarith) hw))
  have hpos : ∀ w ∈ ball c (r/2), 0 < (g w).re := by
    intro w hw
    rw [hre w hw]
    exact Real.log_pos (hlate m hm w (ball_subset_closedBall hw))
  have hfd : DifferentiableOn ℂ g (ball c (r/2)) :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hz2 : z ∈ ball c ((r/2)/2) := by convert hz using 1 <;> ring
  have hhar := positive_real_part_harnack g c (r/2) (by positivity)
    hfd hpos z hz2
  have hzc : z ∈ ball c (r/2) := ball_subset_ball (by linarith) hz
  have hcc := mem_ball_self (by positivity : 0 < r/2) (x:=c)
  rw [hre z hzc,hre c hcc] at hhar
  have hsz : size (P m z) = ‖P m z‖ :=
    max_eq_right (hlate m hm z (ball_subset_closedBall hzc)).le
  have hsc : size (P m c) = ‖P m c‖ := max_eq_right (hlate m hm c hkc).le
  change weight m*Real.log (size (P m z)) ≤ 3*(weight m*Real.log (size (P m c)))
  rw [hsz,hsc]
  have hh := mul_le_mul_of_nonneg_left hhar (weight_pos m).le
  linarith

/-- Actual finite algebraic tangent versus a genuine Mandelbrot-free
parameter disk. The scale-independent constant is explicit. -/
theorem clearance_tangent_bound (n : ℕ) (c : ℂ) (r : ℝ)
    (hc : ‖c‖ ≤ 4) (hr : 0 < r) (hr4 : r ≤ 4)
    (hout : ∀ z ∈ ball c r, 0 < parameterEscape z)
    (hshell : 4 ≤ ‖P n c‖) (hupper : ‖P n c‖ ≤ 20) :
    r*‖J n c‖ ≤ 320*(3*(Real.log 20+Real.log 5)+Real.log 7+1) := by
  let C := 3*(Real.log 20+Real.log 5)+Real.log 7+1
  have hC : 0 < C := by
    dsimp [C]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 20),
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 7)]
  have hcenter := escape_error c c hc n
  change |approx c c n-parameterEscape c| ≤ weight n*Real.log (1+4) at hcenter
  have hs : size (P n c) = ‖P n c‖ := max_eq_right (by linarith)
  change |weight n*Real.log (size (P n c))-parameterEscape c| ≤
    weight n*Real.log (1+4) at hcenter
  rw [hs] at hcenter
  norm_num at hcenter
  have hlog20 := Real.log_le_log (by linarith : 0 < ‖P n c‖) hupper
  have hgcenter : parameterEscape c ≤ weight n*(Real.log 20+Real.log 5) := by
    have hh := (abs_le.mp hcenter).1
    have hm := mul_le_mul_of_nonneg_left hlog20 (weight_pos n).le
    linarith
  obtain ⟨g,hg,hre⟩ := polynomial_log_on_escape_disk n c (r/4)
    (by positivity) (fun z hz => hout z (ball_subset_ball (by linarith) hz))
  have hpos : ∀ z ∈ ball c (r/4), 0 < ((fun z => (C:ℂ)-g z) z).re := by
    intro z hz
    have hzC : ‖z‖ ≤ 6 := by
      have hh := norm_le_of_mem_closedBall (ball_subset_closedBall hz)
      linarith
    have hhar := parameter_escape_harnack c z r hr hout hz
    have hh := escape_error z z hzC n
    change |weight n*Real.log (size (P n z))-parameterEscape z| ≤
      weight n*Real.log (1+6) at hh
    norm_num at hh
    have hlog : Real.log ‖P n z‖ ≤ Real.log (size (P n z)) := by
      by_cases hn : P n z = 0
      · simp [hn,size]
      · exact Real.log_le_log (norm_pos_iff.mpr hn) (norm_le_size _)
    have hbound : Real.log ‖P n z‖ ≤ C-1 := by
      have h₁ := (abs_le.mp hh).2
      have h₂ := mul_le_mul_of_nonneg_left hlog (weight_pos n).le
      have h₃ : weight n*Real.log ‖P n z‖ ≤ weight n*(C-1) := by
        dsimp [C]
        linarith
      exact (mul_le_mul_iff_of_pos_left (weight_pos n)).mp h₃
    simp only [Complex.sub_re,Complex.ofReal_re,hre z hz]
    linarith
  have hfd : DifferentiableOn ℂ (fun z => (C:ℂ)-g z) (ball c (r/4)) :=
    differentiable_const.differentiableOn.sub
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
  have hder := positive_real_part_derivative (fun z => (C:ℂ)-g z) c (r/4)
    (by positivity) hfd hpos
  have hcc := mem_ball_self (by positivity : 0 < r/4) (x:=c)
  have hd : deriv (fun z => (C:ℂ)-g z) c = -(J n c/P n c) := by
    simpa using ((hasDerivAt_const c (C:ℂ)).sub (hg c hcc)).deriv
  rw [hd,norm_neg,norm_div] at hder
  simp only [Complex.sub_re,Complex.ofReal_re,hre c hcc] at hder
  have hp : 0 < ‖P n c‖ := by linarith
  have hl : 0 ≤ Real.log ‖P n c‖ := Real.log_nonneg (by linarith)
  have h₁ : (r/4)*(‖J n c‖/‖P n c‖) ≤ 4*C := by linarith
  have h₂ : (r*‖J n c‖)/(4*‖P n c‖) ≤ 4*C := by
    convert h₁ using 1 <;> ring
  have h₃ := (div_le_iff₀ (by positivity : 0 < 4*‖P n c‖)).mp h₂
  have h₄ := mul_le_mul_of_nonneg_left hupper hC.le
  change r*‖J n c‖ ≤ 320*C
  nlinarith only [h₃,h₄]

end
end PhaseLockedEscapeClearance
