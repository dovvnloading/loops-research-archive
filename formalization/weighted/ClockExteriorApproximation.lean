import Mathlib

/-!
# The exterior approximation obstruction to algebraic clock rigidity

For the actual parameters c = -2, d = 0, a nonrational inverse of the
Joukowski map on the real exterior satisfies the exact clock identity.
Finite continuants approximate it exponentially with only linear
rational degree. The same approximate map can be reused at every clock.
No claim of exact global rational semiconjugacy is made.
-/

namespace ClockExteriorApproximation

open Polynomial
noncomputable section

set_option maxHeartbeats 2000000

def exteriorRoot (x : ℝ) : ℝ := (x + Real.sqrt (x^2-4))/2

theorem root_bounds (x : ℝ) (hx : 3 ≤ x) :
    2 ≤ exteriorRoot x ∧ exteriorRoot x ≤ x := by
  have ht : 0 ≤ x^2-4 := by nlinarith
  have hs := Real.sq_sqrt ht
  have hn := Real.sqrt_nonneg (x^2-4)
  have h1 : 1 ≤ Real.sqrt (x^2-4) := by
    by_contra h
    have h' : Real.sqrt (x^2-4) < 1 := lt_of_not_ge h
    nlinarith [mul_nonneg (sub_nonneg.mpr h'.le) (add_nonneg hn zero_le_one)]
  have h2 : Real.sqrt (x^2-4) ≤ x := by
    by_contra h
    have h' : x < Real.sqrt (x^2-4) := lt_of_not_ge h
    have hh := mul_pos (sub_pos.mpr h') (show 0 < Real.sqrt (x^2-4)+x by linarith)
    nlinarith
  unfold exteriorRoot
  constructor <;> linarith

theorem root_equation (x : ℝ) (hx : 3 ≤ x) :
    exteriorRoot x ^ 2 - x * exteriorRoot x + 1 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ x^2-4 by nlinarith)
  unfold exteriorRoot
  nlinarith

theorem root_fixed (x : ℝ) (hx : 3 ≤ x) :
    exteriorRoot x = x - (exteriorRoot x)⁻¹ := by
  have hn : exteriorRoot x ≠ 0 := by linarith [(root_bounds x hx).1]
  have he := root_equation x hx
  field_simp [hn]
  nlinarith

theorem root_unique_large (x a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hae : a^2-x*a+1=0) (hbe : b^2-x*b+1=0) : a=b := by
  by_contra h
  have he : (a-b)*(a+b-x)=0 := by nlinarith only [hae,hbe]
  have hx : a+b=x := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h))
  have hp : a*b=1 := by rw [← hx] at hae; nlinarith
  have hm : 4 ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  linarith

/-- The exact inverse-Joukowski identity on the real exterior. -/
theorem exterior_root_clock (x : ℝ) (hx : 3 ≤ x) :
    exteriorRoot (x^2-2) = exteriorRoot x ^ 2 := by
  have hy : 3 ≤ x^2-2 := by nlinarith
  have h := root_equation x hx
  have hr := (root_bounds x hx).1
  apply root_unique_large (x^2-2) _ _
    (root_bounds _ hy).1 (by nlinarith) (root_equation _ hy)
  calc
    _ = (exteriorRoot x ^ 2 + x*exteriorRoot x + 1) *
        (exteriorRoot x ^ 2 - x*exteriorRoot x + 1) := by ring
    _ = 0 := by rw [h,mul_zero]

/-- Finite continued fractions, starting with the identity. -/
def approx : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => x - (approx n x)⁻¹

theorem approx_error_step (x a : ℝ) (hx : 3 ≤ x)
    (ha : exteriorRoot x ≤ a) :
    x-a⁻¹-exteriorRoot x = (a-exteriorRoot x)/(a*exteriorRoot x) := by
  have hr := (root_bounds x hx).1
  have ha0 : a ≠ 0 := by linarith
  have hr0 : exteriorRoot x ≠ 0 := by linarith
  conv_lhs => rw [root_fixed x hx]
  field_simp [ha0,hr0]
  ring

/-- Uniform exponential convergence on the entire real half-line x>=3. -/
theorem approx_bounds (n : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    exteriorRoot x ≤ approx n x ∧ approx n x ≤ x ∧
      approx n x-exteriorRoot x ≤ (1/2:ℝ)*(1/4)^n := by
  have hr := (root_bounds x hx).1
  have hr0 : 0 < exteriorRoot x := by linarith
  induction n with
  | zero =>
    have he := root_fixed x hx
    have hi : (exteriorRoot x)⁻¹ ≤ (1/2:ℝ) := by
      rw [inv_le_comm₀ hr0 (by norm_num : 0 < (1/2:ℝ))]
      norm_num
      exact hr
    simp only [approx,pow_zero,mul_one]
    exact ⟨(root_bounds x hx).2,le_rfl,by linarith⟩
  | succ n ih =>
    obtain ⟨ha,hax,he⟩ := ih
    have hapos : 0 < approx n x := by linarith
    have hprod : 4 ≤ approx n x*exteriorRoot x := by
      nlinarith [mul_nonneg (show 0 ≤ approx n x-2 by linarith)
        (show 0 ≤ exteriorRoot x-2 by linarith)]
    have hstep := approx_error_step x (approx n x) hx ha
    have hnon : 0 ≤ (approx n x-exteriorRoot x)/(approx n x*exteriorRoot x) :=
      div_nonneg (sub_nonneg.mpr ha) (mul_nonneg hapos.le hr0.le)
    have hbound : (approx n x-exteriorRoot x)/(approx n x*exteriorRoot x) ≤
        ((1/2:ℝ)*(1/4)^n)/4 := by
      apply (div_le_iff₀ (mul_pos hapos hr0)).mpr
      have hh : 0 ≤ ((1/2:ℝ)*(1/4)^n)/4 := by positivity
      have hh' := mul_le_mul_of_nonneg_left hprod hh
      nlinarith
    change exteriorRoot x ≤ x-(approx n x)⁻¹ ∧
      x-(approx n x)⁻¹ ≤ x ∧
      x-(approx n x)⁻¹-exteriorRoot x ≤ (1/2:ℝ)*(1/4)^(n+1)
    refine ⟨by linarith,sub_le_self _ (inv_nonneg.mpr hapos.le),?_⟩
    rw [hstep,pow_succ]
    linarith

theorem approx_positive (n : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    2 ≤ approx n x :=
  (root_bounds x hx).1.trans (approx_bounds n x hx).1

/-- A fixed noncollapse estimate, independent of the approximation depth. -/
theorem approx_increasing_gap (n : ℕ) (x y : ℝ) (hx : 3 ≤ x) (hxy : x ≤ y) :
    y-x ≤ approx n y-approx n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : 0 < approx n x := by linarith [approx_positive n x hx]
    have hq : 0 < approx n y := by linarith [approx_positive n y (hx.trans hxy)]
    have hle : approx n x ≤ approx n y := by linarith
    have hinv : (approx n y)⁻¹ ≤ (approx n x)⁻¹ :=
      (inv_le_inv₀ hq hp).2 hle
    simp only [approx]
    linarith

/-- Actual clock residual on a fixed exterior interval. Neither the input
interval nor the output separation shrinks as n grows. -/
theorem approx_clock_error (n : ℕ) (x : ℝ) (hx : 3 ≤ x) (hx' : x ≤ 4) :
    |approx n (x^2-2)-(approx n x)^2| ≤ (9/2:ℝ)*(1/4)^n := by
  have hy : 3 ≤ x^2-2 := by nlinarith
  obtain ⟨ha,ha',hae⟩ := approx_bounds n x hx
  obtain ⟨hb,hb',hbe⟩ := approx_bounds n (x^2-2) hy
  have hr := exterior_root_clock x hx
  have hp := (root_bounds x hx).1
  have hp' := (root_bounds x hx).2
  have hsum : 0 ≤ approx n x+exteriorRoot x := by linarith
  have hsum' : approx n x+exteriorRoot x ≤ 8 := by linarith
  have herr : 0 ≤ approx n x-exteriorRoot x := sub_nonneg.mpr ha
  have hmul := mul_le_mul hae hsum' hsum (by positivity : 0 ≤ (1/2:ℝ)*(1/4)^n)
  have hsq : (approx n x)^2-exteriorRoot x^2 ≤ 4*(1/4:ℝ)^n := by nlinarith
  have hsq0 : 0 ≤ (approx n x)^2-exteriorRoot x^2 := by
    nlinarith [mul_nonneg herr hsum]
  rw [hr] at hb hbe
  apply abs_le.mpr
  constructor <;> linarith

/-- Integer-coefficient continuants, here viewed over the reals. -/
def numDen : ℕ → ℝ[X] × ℝ[X]
  | 0 => (X,1)
  | n+1 => (X*(numDen n).1-(numDen n).2,(numDen n).1)

theorem continuant_degree (n : ℕ) :
    (numDen n).1.natDegree ≤ n+1 ∧ (numDen n).2.natDegree ≤ n := by
  induction n with
  | zero => simp [numDen]
  | succ n ih =>
    change (X*(numDen n).1-(numDen n).2).natDegree ≤ n+1+1 ∧
      (numDen n).1.natDegree ≤ n+1
    refine ⟨?_,ih.1⟩
    apply le_trans natDegree_sub_le
    apply max_le
    · have h := natDegree_mul_le (p := (X:ℝ[X])) (q := (numDen n).1)
      rw [natDegree_X] at h
      omega
    · omega

theorem continuant_eval (n : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    0 < (numDen n).1.eval x ∧ 0 < (numDen n).2.eval x ∧
      (numDen n).1.eval x/(numDen n).2.eval x = approx n x := by
  induction n with
  | zero => simp [numDen,approx]; linarith
  | succ n ih =>
    obtain ⟨ha,hb,he⟩ := ih
    let a := (numDen n).1.eval x
    let b := (numDen n).2.eval x
    have hratio : (x*a-b)/a = x-(a/b)⁻¹ := by
      field_simp [a,b,ne_of_gt ha,ne_of_gt hb]
      ring
    change (0 < (X*(numDen n).1-(numDen n).2).eval x) ∧
      0 < (numDen n).1.eval x ∧
      (X*(numDen n).1-(numDen n).2).eval x/(numDen n).1.eval x = approx (n+1) x
    simp only [eval_sub,eval_mul,eval_X]
    change 0 < x*a-b ∧ 0 < a ∧ (x*a-b)/a = approx (n+1) x
    have hre : (x*a-b)/a = approx (n+1) x := by
      rw [hratio,show a/b=approx n x from he]
      rfl
    refine ⟨?_,ha,hre⟩
    have hp : 0 < (x*a-b)/a := by rw [hre]; linarith [approx_positive (n+1) x hx]
    exact (div_pos_iff_of_pos_right ha).mp hp

def ratEval (n : ℕ) (x : ℝ) : ℝ :=
  (numDen n).1.eval x/(numDen n).2.eval x

theorem ratEval_eq (n : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    ratEval n x = approx n x := (continuant_eval n x hx).2.2

theorem rational_clock_error (n : ℕ) (x : ℝ) (hx : 3 ≤ x) (hx' : x ≤ 4) :
    |ratEval n (x^2-2)-(ratEval n x)^2| ≤ (9/2:ℝ)*(1/4)^n := by
  rw [ratEval_eq n _ (by nlinarith),ratEval_eq n x hx]
  exact approx_clock_error n x hx hx'

theorem rational_anchor_gap (n : ℕ) : 1 ≤ ratEval n 4-ratEval n 3 := by
  rw [ratEval_eq n 4 (by norm_num),ratEval_eq n 3 le_rfl]
  simpa using approx_increasing_gap n 3 4 le_rfl (by norm_num)

/-- All edges can use the same degree-(n+1)-bounded rational map and
the same entire input interval. A total defect bound for L arbitrary
clocks follows by summing the uniform residual estimate. -/
theorem repeated_clock_error (n L : ℕ) (x : Fin L → ℝ)
    (hx : ∀ i, 3 ≤ x i ∧ x i ≤ 4) :
    (∑ i : Fin L, |ratEval n ((x i)^2-2)-(ratEval n (x i))^2|)
      ≤ L*((9/2:ℝ)*(1/4)^n) := by
  calc
    _ ≤ ∑ _i : Fin L, ((9/2:ℝ)*(1/4)^n) :=
      Finset.sum_le_sum (fun i _ => rational_clock_error n (x i) (hx i).1 (hx i).2)
    _ = _ := by simp

/-- Actual real parameters in the bounded critical-orbit locus.
The c=-2 orbit is 0,-2,2,2,..., whereas the target c=0 orbit is zero. -/
def orbit (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (orbit c n)^2+c

theorem zero_orbit (n : ℕ) : orbit 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit,ih]

theorem minus_two_orbit (n : ℕ) : orbit (-2) (n+2)=2 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih => change (orbit (-2) (n+2))^2-2=2; rw [ih]; norm_num

theorem real_parameters_bounded (n : ℕ) :
    |orbit (-2) n| ≤ 2 ∧ |orbit 0 n| ≤ 2 := by
  constructor
  · cases n with
    | zero => norm_num [orbit]
    | succ n =>
      cases n with
      | zero => norm_num [orbit]
      | succ n => rw [show n+1+1=n+2 by omega,minus_two_orbit]; norm_num
  · rw [zero_orbit]; norm_num

end
end ClockExteriorApproximation
