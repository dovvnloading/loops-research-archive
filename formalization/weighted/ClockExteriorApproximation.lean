import Mathlib

/-!
# A universal exterior approximation obstruction for quadratic clocks

An elementary rational iteration on the entire forward invariant region
|z| >= 8 gives arbitrarily accurate comparison maps for ANY two parameters
of norm at most 3. No Böttcher existence theorem is needed. The number of
clocks can grow faster than the binary logarithm of the degree, even when
the summed value defect over 4B+1 probes per edge tends to zero.

The residual here is the ordinary finite-value difference (hence also
bounds the chordal difference), not an unnormalized polynomial cross product.
-/

namespace ClockExteriorApproximation

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def correction (c d : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n+1, z => (c-d+correction c d n (z^2+c)-(correction c d n z)^2)/(2*z)

def chart (c d : ℂ) (n : ℕ) (z : ℂ) : ℂ := z+correction c d n z

def residual (c d : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  chart c d n (z^2+c)-(chart c d n z)^2-d

theorem exterior_invariant (c z : ℂ) (hc : ‖c‖ ≤ 3) (hz : 8 ≤ ‖z‖) :
    8 ≤ ‖z^2+c‖ := by
  have h : ‖z‖^2 ≤ ‖z^2+c‖+‖c‖ := calc
    _ = ‖z^2‖ := (norm_pow z 2).symm
    _ = ‖(z^2+c)-c‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
  nlinarith [mul_nonneg (show 0 ≤ ‖z‖-8 by linarith)
    (show 0 ≤ ‖z‖+8 by positivity)]

theorem denominator_bound (z : ℂ) (hz : 8 ≤ ‖z‖) :
    16 ≤ ‖(2:ℂ)*z‖ := by
  rw [norm_mul]
  have h : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h]
  linarith

theorem correction_bound (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n : ℕ) (z : ℂ) (hz : 8 ≤ ‖z‖) : ‖correction c d n z‖ ≤ 1 := by
  induction n generalizing z with
  | zero => simp [correction]
  | succ n ih =>
    have h1 := ih z hz
    have h2 := ih (z^2+c) (exterior_invariant c z hc hz)
    have hsq : ‖(correction c d n z)^2‖ ≤ 1 := by
      rw [norm_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1)
        (show 0 ≤ 1+‖correction c d n z‖ by positivity)]
    have ht : ‖c-d+correction c d n (z^2+c)-(correction c d n z)^2‖ ≤ 8 := calc
      _ ≤ ‖c-d+correction c d n (z^2+c)‖+
          ‖(correction c d n z)^2‖ := norm_sub_le _ _
      _ ≤ (‖c-d‖+‖correction c d n (z^2+c)‖)+
          ‖(correction c d n z)^2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 8 := by linarith [norm_sub_le c d]
    have hden := denominator_bound z hz
    change ‖(c-d+correction c d n (z^2+c)-(correction c d n z)^2)/(2*z)‖ ≤ 1
    rw [norm_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖(2:ℂ)*z‖)).2 (by linarith)

def delta (c d : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  correction c d (n+1) z-correction c d n z

def amplitude (n : ℕ) : ℝ := (1/2)*(3/16)^n

theorem amplitude_nonneg (n : ℕ) : 0 ≤ amplitude n := by unfold amplitude; positivity

theorem amplitude_succ (n : ℕ) : amplitude (n+1) = (3/16)*amplitude n := by
  unfold amplitude
  rw [pow_succ]
  ring

theorem delta_formula (c d : ℂ) (n : ℕ) (z : ℂ) :
    delta c d (n+1) z =
    (delta c d n (z^2+c)-
      (correction c d (n+1) z+correction c d n z)*delta c d n z)/(2*z) := by
  unfold delta
  change (c-d+correction c d (n+1) (z^2+c)-(correction c d (n+1) z)^2)/(2*z) -
      (c-d+correction c d n (z^2+c)-(correction c d n z)^2)/(2*z) = _
  ring

theorem difference_numerator_bound (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n : ℕ) (z : ℂ) (hz : 8 ≤ ‖z‖) (e : ℝ) (he : 0 ≤ e)
    (ha : ‖delta c d n z‖ ≤ e) (hb : ‖delta c d n (z^2+c)‖ ≤ e) :
    ‖delta c d n (z^2+c)-
      (correction c d (n+1) z+correction c d n z)*delta c d n z‖ ≤ 3*e := by
  have hs : ‖correction c d (n+1) z+correction c d n z‖ ≤ 2 := by
    linarith [norm_add_le (correction c d (n+1) z) (correction c d n z),
      correction_bound c d hc hd (n+1) z hz, correction_bound c d hc hd n z hz]
  have hp : ‖(correction c d (n+1) z+correction c d n z)*delta c d n z‖ ≤ 2*e := by
    rw [norm_mul]
    exact mul_le_mul hs ha (norm_nonneg _) (by norm_num)
  linarith [norm_sub_le (delta c d n (z^2+c))
    ((correction c d (n+1) z+correction c d n z)*delta c d n z)]

theorem delta_bound (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n : ℕ) (z : ℂ) (hz : 8 ≤ ‖z‖) : ‖delta c d n z‖ ≤ amplitude n := by
  induction n generalizing z with
  | zero =>
    have hden := denominator_bound z hz
    have hnum : ‖c-d‖ ≤ 6 := by linarith [norm_sub_le c d]
    simp only [delta,correction,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,amplitude,pow_zero,mul_one,norm_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖(2:ℂ)*z‖)).2 (by linarith)
  | succ n ih =>
    have hden := denominator_bound z hz
    have he := amplitude_nonneg n
    have ht := difference_numerator_bound c d hc hd n z hz (amplitude n) he
      (ih z hz) (ih (z^2+c) (exterior_invariant c z hc hz))
    rw [delta_formula,norm_div,amplitude_succ]
    apply (div_le_iff₀ (by linarith : 0 < ‖(2:ℂ)*z‖)).2
    have hp := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ (3/16:ℝ)*amplitude n by positivity)
    nlinarith

theorem residual_formula (c d : ℂ) (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    residual c d (n+1) z =
    delta c d n (z^2+c)-
      (correction c d (n+1) z+correction c d n z)*delta c d n z := by
  have he : 2*z*correction c d (n+1) z =
      c-d+correction c d n (z^2+c)-(correction c d n z)^2 := by
    change 2*z*((c-d+correction c d n (z^2+c)-(correction c d n z)^2)/(2*z)) = _
    field_simp [hz]
  unfold residual chart delta
  linear_combination -he

/-- Uniform ordinary-value residual on the entire forward invariant exterior,
with no truncation of the orbit region or phase choices. -/
theorem uniform_error (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n : ℕ) (z : ℂ) (hz : 8 ≤ ‖z‖) :
    ‖residual c d n z‖ ≤ 8*(3/16:ℝ)^n := by
  cases n with
  | zero =>
    simp only [residual,chart,correction,add_zero,pow_zero,mul_one,add_sub_cancel_left]
    linarith [norm_sub_le c d]
  | succ n =>
    have hz0 : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
    rw [residual_formula c d n z hz0]
    have ht := difference_numerator_bound c d hc hd n z hz (amplitude n)
      (amplitude_nonneg n) (delta_bound c d hc hd n z hz)
      (delta_bound c d hc hd n _ (exterior_invariant c z hc hz))
    calc
      _ ≤ 3*amplitude n := ht
      _ = 8*(3/16:ℝ)^(n+1) := by unfold amplitude; rw [pow_succ]; ring

/-- A uniform two-point noncollapse witness. More generally the chart is
within one of the identity everywhere on the exterior. -/
theorem separated_values (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n : ℕ) (z w : ℂ) (hz : 8 ≤ ‖z‖) (hw : 8 ≤ ‖w‖) :
    ‖z-w‖-2 ≤ ‖chart c d n z-chart c d n w‖ := by
  have he : z-w = (chart c d n z-chart c d n w)-
      (correction c d n z-correction c d n w) := by unfold chart; ring
  have ht := norm_sub_le (chart c d n z-chart c d n w)
    (correction c d n z-correction c d n w)
  rw [← he] at ht
  linarith [norm_sub_le (correction c d n z) (correction c d n w),
    correction_bound c d hc hd n z hz,correction_bound c d hc hd n w hw]

theorem fixed_anchor (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3) (n : ℕ) :
    2 ≤ ‖chart c d n 12-chart c d n 8‖ := by
  have h := separated_values c d hc hd n 12 8 (by norm_num) (by norm_num)
  norm_num at h
  exact h

abbrev Poly := Polynomial ℂ

def sourcePoly (c : ℂ) : Poly := X^2+C c

def numDen (c d : ℂ) : ℕ → Poly × Poly
  | 0 => (0,1)
  | n+1 =>
    let A := (numDen c d n).1
    let B := (numDen c d n).2
    let Q := B.comp (sourcePoly c)
    (C (c-d)*Q*B^2+(A.comp (sourcePoly c))*B^2-A^2*Q,
      C 2*X*Q*B^2)

def degreeCap : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*degreeCap n+1

theorem cap_bound (n : ℕ) : degreeCap n + 1 ≤ 4^n := by
  induction n with
  | zero => simp [degreeCap]
  | succ n ih =>
    rw [degreeCap,pow_succ]
    omega

theorem source_degree (c : ℂ) : (sourcePoly c).natDegree = 2 := by simp [sourcePoly]

theorem numDen_degree (c d : ℂ) (n : ℕ) :
    (numDen c d n).1.natDegree ≤ degreeCap n ∧
    (numDen c d n).2.natDegree ≤ degreeCap n := by
  induction n with
  | zero => simp [numDen,degreeCap]
  | succ n ih =>
    let A := (numDen c d n).1
    let B := (numDen c d n).2
    let Q := B.comp (sourcePoly c)
    let T := degreeCap n
    have ha : A.natDegree ≤ T := ih.1
    have hb : B.natDegree ≤ T := ih.2
    have hq : Q.natDegree ≤ 2*T := by
      dsimp [Q]
      rw [natDegree_comp,source_degree]
      omega
    have hac : (A.comp (sourcePoly c)).natDegree ≤ 2*T := by
      rw [natDegree_comp,source_degree]
      omega
    have hB2 : (B^2).natDegree ≤ 2*T := by rw [natDegree_pow]; omega
    have hA2 : (A^2).natDegree ≤ 2*T := by rw [natDegree_pow]; omega
    have hCQ : (C (c-d)*Q).natDegree ≤ 2*T := by
      have h := natDegree_mul_le (p:=C (c-d)) (q:=Q)
      rw [natDegree_C] at h
      omega
    have hleft : (C (c-d)*Q*B^2).natDegree ≤ 4*T :=
      natDegree_mul_le.trans (by omega)
    have hmid : ((A.comp (sourcePoly c))*B^2).natDegree ≤ 4*T :=
      natDegree_mul_le.trans (by omega)
    have hright : (A^2*Q).natDegree ≤ 4*T :=
      natDegree_mul_le.trans (by omega)
    have hsum : (C (c-d)*Q*B^2+(A.comp (sourcePoly c))*B^2).natDegree ≤ 4*T :=
      (natDegree_add_le _ _).trans (max_le hleft hmid)
    have hCX : (C (2:ℂ)*X).natDegree ≤ 1 := by
      have h := natDegree_mul_le (p:=C (2:ℂ)) (q:=(X:Poly))
      simpa using h
    have hCXQ : (C (2:ℂ)*X*Q).natDegree ≤ 2*T+1 :=
      natDegree_mul_le.trans (by omega)
    change (C (c-d)*Q*B^2+(A.comp (sourcePoly c))*B^2-A^2*Q).natDegree ≤ 4*T+1 ∧
      (C 2*X*Q*B^2).natDegree ≤ 4*T+1
    exact ⟨(natDegree_sub_le _ _).trans (max_le (by omega) (by omega)),
      natDegree_mul_le.trans (by omega)⟩

/-- Exact rational representation on the exterior; no pole occurs there. -/
theorem numDen_eval (c d : ℂ) (hc : ‖c‖ ≤ 3)
    (n : ℕ) (z : ℂ) (hz : 8 ≤ ‖z‖) :
    (numDen c d n).2.eval z ≠ 0 ∧
    (numDen c d n).1.eval z/(numDen c d n).2.eval z = correction c d n z := by
  induction n generalizing z with
  | zero => simp [numDen,correction]
  | succ n ih =>
    obtain ⟨hb,he⟩ := ih z hz
    obtain ⟨hbf,hef⟩ := ih (z^2+c) (exterior_invariant c z hc hz)
    have hz0 : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
    let a := (numDen c d n).1.eval z
    let b := (numDen c d n).2.eval z
    let af := (numDen c d n).1.eval (z^2+c)
    let bf := (numDen c d n).2.eval (z^2+c)
    simp only [numDen,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_comp,sourcePoly]
    change 2*z*bf*b^2 ≠ 0 ∧
      ((c-d)*bf*b^2+af*b^2-a^2*bf)/(2*z*bf*b^2) = correction c d (n+1) z
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz0) hbf)
      (pow_ne_zero 2 hb),?_⟩
    change _ = (c-d+correction c d n (z^2+c)-(correction c d n z)^2)/(2*z)
    rw [← he,← hef]
    change _ = (c-d+af/bf-(a/b)^2)/(2*z)
    field_simp [show b ≠ 0 from hb,show bf ≠ 0 from hbf,hz0]
    <;> ring

def numerator (c d : ℂ) (n : ℕ) : Poly :=
  X*(numDen c d n).2+(numDen c d n).1

def denominator (c d : ℂ) (n : ℕ) : Poly := (numDen c d n).2

theorem chart_degree_bound (c d : ℂ) (n : ℕ) :
    max (numerator c d n).natDegree (denominator c d n).natDegree ≤ 4^n := by
  obtain ⟨ha,hb⟩ := numDen_degree c d n
  have hcap := cap_bound n
  apply max_le
  · unfold numerator
    apply (natDegree_add_le _ _).trans
    apply max_le
    · have h := natDegree_mul_le (p:=(X:Poly)) (q:=(numDen c d n).2)
      rw [natDegree_X] at h
      omega
    · omega
  · unfold denominator
    omega

theorem chart_rational_eval (c d : ℂ) (hc : ‖c‖ ≤ 3) (n : ℕ) (z : ℂ)
    (hz : 8 ≤ ‖z‖) :
    (denominator c d n).eval z ≠ 0 ∧
      (numerator c d n).eval z/(denominator c d n).eval z = chart c d n z := by
  obtain ⟨hb,he⟩ := numDen_eval c d hc n z hz
  refine ⟨hb,?_⟩
  simp only [numerator,denominator,eval_add,eval_mul,eval_X,chart]
  rw [← he]
  field_simp [hb]
  <;> ring

/-- A full 4B+1 probes per edge can be used. They may be placed anywhere
in the exterior and need not be the same on different edges. -/
theorem all_probe_error (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n L : ℕ) (z : Fin L → Fin (4*4^n+1) → ℂ)
    (hz : ∀ j i, 8 ≤ ‖z j i‖) :
    (∑ j : Fin L, ∑ i : Fin (4*4^n+1), ‖residual c d n (z j i)‖)
      ≤ 40*(L:ℝ)*(3/4:ℝ)^n := by
  have h1 : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ∑ _j : Fin L, ∑ _i : Fin (4*4^n+1), 8*(3/16:ℝ)^n :=
      Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun i _ => uniform_error c d hc hd n (z j i) (hz j i)))
    _ = (L:ℝ)*((4*4^n+1:ℕ):ℝ)*(8*(3/16:ℝ)^n) := by simp; ring
    _ ≤ (L:ℝ)*(5*(4:ℝ)^n)*(8*(3/16:ℝ)^n) := by
      push_cast
      gcongr
      linarith
    _ = _ := by
      rw [show (3/4:ℝ)=4*(3/16) by norm_num,mul_pow]
      ring

/-- The permitted degree is exponentially below the exact threshold
when the chosen horizon is L=3n+3. -/
theorem degree_below_threshold (n : ℕ) : 4^n < 2^(3*n+1) := by
  have h : (2:ℕ)^n ≥ 1 := Nat.one_le_pow _ _ (by decide)
  have he : (2:ℕ)^(3*n+1)=2*(4^n*2^n) := by
    rw [pow_add,pow_mul]
    norm_num
    rw [show (8:ℕ)=4*2 by decide,mul_pow]
    ring
  rw [he]
  have hp : 0 < (4:ℕ)^n := pow_pos (by decide) _
  nlinarith

theorem linear_geometric (n : ℕ) : (n:ℝ)+1 ≤ 6*(7/6:ℝ)^n := by
  have h : 1+(n:ℝ)/6 ≤ (7/6:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have hh := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 7/6)
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith

theorem chosen_horizon_error (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3)
    (n : ℕ) (z : Fin (3*n+3) → Fin (4*4^n+1) → ℂ)
    (hz : ∀ j i, 8 ≤ ‖z j i‖) :
    (∑ j : Fin (3*n+3), ∑ i : Fin (4*4^n+1), ‖residual c d n (z j i)‖)
      ≤ 720*(7/8:ℝ)^n := by
  calc
    _ ≤ 40*((3*n+3:ℕ):ℝ)*(3/4:ℝ)^n := all_probe_error c d hc hd n _ z hz
    _ = 120*((n:ℝ)+1)*(3/4:ℝ)^n := by push_cast; ring
    _ ≤ 120*(6*(7/6:ℝ)^n)*(3/4:ℝ)^n := by
      gcongr
      exact linear_geometric n
    _ = _ := by
      rw [show (7/8:ℝ)=(7/6)*(3/4) by norm_num,mul_pow]
      ring

theorem error_envelope_tends_zero :
    Tendsto (fun n : ℕ => 720*(7/8:ℝ)^n) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (720:ℝ))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7/8:ℝ))
      (by norm_num : (7/8:ℝ) < 1))

end
end ClockExteriorApproximation
