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
  | zero => simpa [J] using (differentiable_const (1:ℂ) : Differentiable ℂ (fun _ : ℂ => (1:ℂ)))
  | succ n ih =>
    change Differentiable ℂ (fun c => 2*P n c*J n c+1)
    exact ((((differentiable_const (2:ℂ) : Differentiable ℂ (fun _ : ℂ => (2:ℂ))).mul (P_entire n)).mul ih).add_const 1)

/-- A zero of any finite critical-value polynomial is an actual bounded
critical-orbit parameter. No density of such parameters is used. -/
theorem zero_P_zero_escape (n : ℕ) (c : ℂ) (h : P n c = 0) :
    parameterEscape c = 0 := by
  have he := escape_iterate c c n
  change escape c (P n c) = (2:ℝ)^n * parameterEscape c at he
  rw [h] at he
  have hp := parameterEscape_critical c
  have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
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
      (differentiable_const (1:ℂ) : Differentiable ℂ (fun _ : ℂ => (1:ℂ))).differentiableOn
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
    (differentiable_const (C:ℂ) : Differentiable ℂ (fun _ : ℂ => (C:ℂ))).differentiableOn.sub
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
  have hder := positive_real_part_derivative (fun z => (C:ℂ)-g z) c (r/4)
    (by positivity) hfd hpos
  have hcc := mem_ball_self (by positivity : 0 < r/4) (x:=c)
  have hd : deriv (fun z => (C:ℂ)-g z) c = -(J n c/P n c) := by
    have hh := (hasDerivAt_const c (C:ℂ)).sub (hg c hcc)
    change HasDerivAt (fun z : ℂ => (C:ℂ)-g z) (0-J n c/P n c) c at hh
    simpa only [zero_sub] using hh.deriv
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

namespace PhaseLockedEscapeClearance
open Set Metric Filter QuadraticEscape PhaseLockedEscapeShells
open scoped Topology
noncomputable section

/-- The actual bounded critical-orbit locus, via the already proved
equivalence of zero escape with a bounded orbit. -/
def Mzero : Set ℂ := {c | parameterEscape c = 0}

/-- One finite polynomial sublevel, with exactly the same critical-value
clock as the phase-locked contours. -/
def K (n : ℕ) : Set ℂ := {c | ‖P n c‖ ≤ 4}

theorem Mzero_closed : IsClosed Mzero :=
  isClosed_eq parameterEscape_continuous continuous_const

theorem zero_mem_Mzero : (0:ℂ) ∈ Mzero :=
  zero_P_zero_escape 0 0 rfl

theorem Mzero_nonempty : Mzero.Nonempty := ⟨0,zero_mem_Mzero⟩

theorem Mzero_subset_K (n : ℕ) : Mzero ⊆ K n := by
  intro c hc
  change parameterEscape c = 0 at hc
  change ‖P n c‖ ≤ 4
  by_contra h
  have he := shell_escapes c n (le_of_lt (lt_of_not_ge h))
  linarith

theorem K_closed (n : ℕ) : IsClosed (K n) :=
  isClosed_le (P_entire n).continuous.norm continuous_const

theorem K_radius_four (n : ℕ) : K n ⊆ closedBall (0:ℂ) 4 := by
  intro c hc
  change ‖P n c‖ ≤ 4 at hc
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  have h4 : 4 < ‖c‖ := lt_of_not_ge h
  have hf := exterior_forever c 0 (by simp [P,orbit]) (by simpa [P,orbit] using h4.le) n
  simp only [Nat.zero_add] at hf
  linarith [hf.1]

theorem K_compact (n : ℕ) : IsCompact (K n) :=
  (isCompact_closedBall (0:ℂ) 4).of_isClosed_subset (K_closed n) (K_radius_four n)

theorem K_nonempty (n : ℕ) : (K n).Nonempty :=
  ⟨0,Mzero_subset_K n zero_mem_Mzero⟩

theorem K_antitone : Antitone K := by
  intro n m hnm c hc
  change ‖P m c‖ ≤ 4 at hc
  change ‖P n c‖ ≤ 4
  by_contra h
  have h4 : 4 < ‖P n c‖ := lt_of_not_ge h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hnm
  have hf := band_forever c n (parameter_le_at_three c n (by linarith))
    (by linarith) j
  rw [hj] at hc
  linarith [hf.2.2]

theorem Mzero_eq_iInter_K : Mzero = ⋂ n, K n := by
  ext c
  constructor
  · intro hc
    exact mem_iInter.mpr (fun n => Mzero_subset_K n hc)
  · intro hc
    change parameterEscape c = 0
    exact (escape_zero_iff_bounded c c).2 ⟨4,fun n => mem_iInter.mp hc n⟩

theorem Mzero_compact : IsCompact Mzero :=
  (K_compact 0).of_isClosed_subset Mzero_closed (Mzero_subset_K 0)

theorem clearance_tangent_integer (n : ℕ) (c : ℂ) (r : ℝ)
    (hc : ‖c‖ ≤ 4) (hr : 0 < r) (hr4 : r ≤ 4)
    (hout : ∀ z ∈ ball c r, 0 < parameterEscape z)
    (hshell : 4 ≤ ‖P n c‖) (hupper : ‖P n c‖ ≤ 20) :
    r*‖J n c‖ ≤ 25000 := by
  have h := clearance_tangent_bound n c r hc hr hr4 hout hshell hupper
  have h20 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
  have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7)
  linarith

/-- The radius in the analytic theorem can be the actual distance to M,
not an independently assumed or numerical clearance. -/
theorem infDist_tangent_integer (n : ℕ) (c : ℂ)
    (hc : ‖c‖ ≤ 4) (hshell : 4 ≤ ‖P n c‖) (hupper : ‖P n c‖ ≤ 20) :
    infDist c Mzero * ‖J n c‖ ≤ 25000 := by
  have he := shell_escapes c n hshell
  have hnot : c ∉ Mzero := ne_of_gt he
  have hpos := (Mzero_closed.notMem_iff_infDist_pos Mzero_nonempty).mp hnot
  have h4 : infDist c Mzero ≤ 4 := by
    have hh := infDist_le_dist_of_mem (x:=c) zero_mem_Mzero
    rw [dist_zero_right] at hh
    exact hh.trans hc
  apply clearance_tangent_integer n c (infDist c Mzero) hc hpos h4 _ hshell hupper
  intro z hz
  have hnotz : z ∉ Mzero := ball_infDist_subset_compl hz
  exact lt_of_le_of_ne (escape_nonneg z z) (Ne.symm hnotz)

/-- Every undetected exterior point in the true finite sublevel has a
later first strict crossing in the finite shell of radii four and twenty. -/
theorem later_strict_escape_shell (n : ℕ) (c : ℂ)
    (hc : c ∈ K n) (he : c ∉ Mzero) :
    ∃ m : ℕ, n < m ∧ 4 < ‖P m c‖ ∧ ‖P m c‖ ≤ 20 := by
  have h4 : ‖c‖ ≤ 4 := by simpa [mem_closedBall,dist_zero_right] using K_radius_four n hc
  have hex : ∃ m : ℕ, 4 < ‖P m c‖ := by
    by_contra hn
    push Not at hn
    exact he ((escape_zero_iff_bounded c c).2 ⟨4,hn⟩)
  let m := Nat.find hex
  have hm : 4 < ‖P m c‖ := Nat.find_spec hex
  have hmn : n < m := by
    by_contra hn
    have hmem : c ∈ K m := K_antitone (le_of_not_gt hn) hc
    exact (not_le_of_gt hm) hmem
  have hmin : ∀ j < m, ‖P j c‖ ≤ 4 := by
    intro j hj
    by_contra hn
    exact (not_le_of_gt hj) (Nat.find_min' hex (lt_of_not_ge hn))
  refine ⟨m,hmn,hm,?_⟩
  cases hh : m with
  | zero => omega
  | succ k =>
    have hk := hmin k (by omega)
    rw [P_succ]
    calc
      ‖(P k c)^2+c‖ ≤ ‖(P k c)^2‖+‖c‖ := norm_add_le _ _
      _ = ‖P k c‖^2+‖c‖ := by rw [norm_pow]
      _ ≤ 20 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg (P k c)) hk 2
        linarith

/-- Uniform inverse-tangent bound on all later shell points implies a
Hausdorff error bound for the actual polynomial sublevel. This direction
does not invoke the normalized root inverse or the Koebe theorem. -/
theorem hausdorff_bound_of_shell_tangent_tail (n : ℕ) (b : ℝ)
    (hb : 0 ≤ b)
    (htail : ∀ m > n, ∀ c : ℂ, ‖c‖ ≤ 4 → 4 < ‖P m c‖ →
      ‖P m c‖ ≤ 20 → 0 < ‖J m c‖ ∧ 1/‖J m c‖ ≤ b) :
    hausdorffDist (K n) Mzero ≤ 25000*b := by
  apply hausdorffDist_le_of_infDist (by positivity)
  · intro c hc
    by_cases hmem : c ∈ Mzero
    · rw [infDist_zero_of_mem hmem]
      positivity
    · obtain ⟨m,hm,hlo,hhi⟩ := later_strict_escape_shell n c hc hmem
      have hc4 : ‖c‖ ≤ 4 := by simpa [mem_closedBall,dist_zero_right] using K_radius_four n hc
      obtain ⟨hj,hb'⟩ := htail m hm c hc4 hlo hhi
      have hclear := infDist_tangent_integer m c hc4 hlo.le hhi
      have hdist : infDist c Mzero ≤ 25000/‖J m c‖ :=
        (le_div_iff₀ hj).mpr hclear
      have hh := mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 25000)
      calc
        infDist c Mzero ≤ 25000/‖J m c‖ := hdist
        _ = 25000*(1/‖J m c‖) := by ring
        _ ≤ 25000*b := hh
  · intro c hc
    rw [infDist_zero_of_mem (Mzero_subset_K n hc)]
    positivity

/-- Any explicit disk inclusion (for example the finite inverse-branch
Koebe quarter inclusion) implies the corresponding distance lower bound.
The disk inclusion is an explicit hypothesis, not an imported axiom. -/
theorem distance_lower_of_inverse_disk (n : ℕ) (c : ℂ)
    (hj : 0 < ‖J n c‖)
    (hdisk : ∀ z ∈ ball c (1/(4*‖J n c‖)), 0 < parameterEscape z) :
    1/‖J n c‖ ≤ 4*infDist c Mzero := by
  have hr : 1/(4*‖J n c‖) ≤ infDist c Mzero := by
    apply (le_infDist Mzero_nonempty).mpr
    intro z hz
    by_contra h
    have hh := hdisk z (mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge h))
    change parameterEscape z = 0 at hz
    linarith
  have hh : 1/(4*‖J n c‖) = (1/‖J n c‖)/4 := by ring
  rw [hh] at hr
  linarith

/-- Transfer a Hausdorff bound to every later radius-four contour tangent,
conditional only on the explicit physical inverse-disk inclusions. -/
theorem contour_tangent_tail_of_hausdorff_bound (n : ℕ) (b : ℝ)
    (h : hausdorffDist (K n) Mzero ≤ b)
    (hdisks : ∀ m > n, ∀ c : ℂ, ‖P m c‖ = 4 →
      0 < ‖J m c‖ ∧ ∀ z ∈ ball c (1/(4*‖J m c‖)), 0 < parameterEscape z) :
    ∀ m > n, ∀ c : ℂ, ‖P m c‖ = 4 → 1/‖J m c‖ ≤ 4*b := by
  intro m hm c hc
  obtain ⟨hj,hdisk⟩ := hdisks m hm c hc
  have hmem : c ∈ K n := K_antitone hm.le (show c ∈ K m from hc.le)
  have hfinite : hausdorffEDist (K n) Mzero ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (K_nonempty n) Mzero_nonempty
      (K_compact n).isBounded Mzero_compact.isBounded
  have hh := infDist_le_hausdorffDist_of_mem hmem hfinite
  linarith [distance_lower_of_inverse_disk m c hj hdisk]

end
end PhaseLockedEscapeClearance
