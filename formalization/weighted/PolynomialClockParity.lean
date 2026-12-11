import Mathlib

/-!
# Polynomial clock delay: parity extraction

The charts are now arbitrary nonconstant complex polynomials, not
necessarily injective or linear.  An exact edge forces its source to be
even or odd, with the sign determined by its degree.  Even degree can be
peeled off as one genuine quadratic step.  Odd degree produces a precise
two-fiber square factorization.
-/

namespace PolynomialClockDelay

open Polynomial

noncomputable section

set_option maxHeartbeats 3000000

abbrev P := Polynomial ℂ

def F (c : ℂ) : P := X^2 + C c

def Edge (c d : ℂ) (p q : P) : Prop :=
  q.comp (F c) = p^2 + C d

def EvenP (p : P) : Prop := p.comp (-X) = p

def OddP (p : P) : Prop := p.comp (-X) = -p

theorem F_degree (c : ℂ) : (F c).natDegree = 2 := by simp [F]

theorem F_mirror (c : ℂ) : (F c).comp (-X) = F c := by
  simp [F, neg_pow]

theorem comp_F_injective (c : ℂ) : Function.Injective (fun p : P => p.comp (F c)) := by
  intro p q h
  have h' : (p-q).comp (F c) = 0 := by simp [sub_comp, h]
  rcases Polynomial.comp_eq_zero_iff.mp h' with hp | hf
  · exact sub_eq_zero.mp hp
  · have e := congrArg natDegree hf.2
    rw [F_degree, natDegree_C] at e
    omega

theorem edge_degree {c d : ℂ} {p q : P} (h : Edge c d p q) :
    p.natDegree = q.natDegree := by
  have e := congrArg natDegree h
  rw [natDegree_comp, F_degree, natDegree_add_C, natDegree_pow] at e
  omega

theorem parity_of_edge {c d : ℂ} {p q : P} (h : Edge c d p q) :
    EvenP p ∨ OddP p := by
  have h' := congrArg (fun r : P => r.comp (-X)) h
  change (q.comp (F c)).comp (-X) = (p^2 + C d).comp (-X) at h'
  rw [comp_assoc, F_mirror, h, add_comp, pow_comp, C_comp] at h'
  have hh : (p.comp (-X)-p)*(p.comp (-X)+p) = 0 := by
    linear_combination -h'
  rcases mul_eq_zero.mp hh with hp | hp
  · exact Or.inl (sub_eq_zero.mp hp)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hp)

theorem even_degree {p : P} (hp : p ≠ 0) (h : EvenP p) :
    Even p.natDegree := by
  have e := congrArg leadingCoeff h
  change (p.comp (-X)).leadingCoeff = p.leadingCoeff at e
  rw [comp_neg_X_leadingCoeff_eq] at e
  rcases Nat.even_or_odd p.natDegree with he | ho
  · exact he
  · rw [ho.neg_one_pow, neg_one_mul] at e
    have hzero : p.leadingCoeff = 0 := by linear_combination -(1/2:ℂ)*e
    exact False.elim (hp (leadingCoeff_eq_zero.mp hzero))

theorem odd_degree {p : P} (hp : p ≠ 0) (h : OddP p) :
    Odd p.natDegree := by
  have e := congrArg leadingCoeff h
  change (p.comp (-X)).leadingCoeff = (-p).leadingCoeff at e
  rw [comp_neg_X_leadingCoeff_eq, leadingCoeff_neg] at e
  rcases Nat.even_or_odd p.natDegree with he | ho
  · rw [he.neg_one_pow, one_mul] at e
    have hzero : p.leadingCoeff = 0 := by linear_combination (1/2:ℂ)*e
    exact False.elim (hp (leadingCoeff_eq_zero.mp hzero))
  · exact ho

theorem edge_even {c d : ℂ} {p q : P} (hp : p ≠ 0)
    (he : Even p.natDegree) (h : Edge c d p q) : EvenP p := by
  rcases parity_of_edge h with h' | h'
  · exact h'
  · have ho := odd_degree hp h'
    rcases he with ⟨a,ha⟩
    rcases ho with ⟨b,hb⟩
    omega

theorem edge_odd {c d : ℂ} {p q : P} (hp : p ≠ 0)
    (ho : Odd p.natDegree) (h : Edge c d p q) : OddP p := by
  rcases parity_of_edge h with h' | h'
  · have he := even_degree hp h'
    rcases he with ⟨a,ha⟩
    rcases ho with ⟨b,hb⟩
    omega
  · exact h'

theorem mirror_coeff (p : P) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1:ℂ)^n*p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, coeff_add, hp, hq, mul_add]
  | monomial k a =>
    have hneg : (-(X:P))^k = C ((-1:ℂ)^k)*X^k := by
      rw [map_pow, ← mul_pow]
      simp
    rw [monomial_comp, hneg, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst k
      simp [mul_comm]
    · simp [h, Ne.symm h]

theorem even_factor (p : P) (h : EvenP p) :
    (contract 2 p).comp (X^2) = p := by
  rw [← expand_eq_comp_X_pow]
  ext n
  rw [coeff_expand (by decide : 0 < 2), coeff_contract (by decide : (2:ℕ) ≠ 0)]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn]
    congr 1
    omega
  · rw [if_neg hn]
    have ho : Odd n := by
      rcases Nat.even_or_odd n with he | ho
      · rcases he with ⟨k,hk⟩
        exact False.elim (hn ⟨k, by omega⟩)
      · exact ho
    have e := congrArg (fun q : P => q.coeff n) h
    change (p.comp (-X)).coeff n = p.coeff n at e
    rw [mirror_coeff, ho.neg_one_pow, neg_one_mul] at e
    linear_combination (1/2:ℂ)*e

theorem odd_zero {p : P} (h : OddP p) : p.eval 0 = 0 := by
  have e := congrArg (fun q : P => q.eval 0) h
  change (p.comp (-X)).eval 0 = (-p).eval 0 at e
  simp only [eval_comp, eval_neg, eval_X, neg_zero] at e
  linear_combination (1/2:ℂ)*e

theorem odd_eval_neg {p : P} (h : OddP p) (z : ℂ) :
    p.eval (-z) = -p.eval z := by
  have e := congrArg (fun q : P => q.eval z) h
  simpa [eval_comp] using e

theorem odd_divX_even {p : P} (h : OddP p) : EvenP p.divX := by
  have hz : p.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using odd_zero h
  have hp : X * p.divX = p := by
    simpa [hz] using X_mul_divX_add p
  have hm := congrArg (fun q : P => q.comp (-X)) hp
  change (X * p.divX).comp (-X) = p.comp (-X) at hm
  rw [mul_comp, X_comp, h] at hm
  unfold EvenP
  have he : X * (p.divX.comp (-X) - p.divX) = 0 := by linear_combination -hm-hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)

theorem odd_factor (p : P) (h : OddP p) :
    ∃ a : P, p = X * a.comp (X^2) := by
  have hz : p.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using odd_zero h
  refine ⟨contract 2 p.divX, ?_⟩
  rw [even_factor _ (odd_divX_even h)]
  simpa [hz] using (X_mul_divX_add p).symm

theorem even_peel (c : ℂ) (p : P) (h : EvenP p) :
    ∃ a : P, p = a.comp (F c) := by
  refine ⟨(contract 2 p).comp (X-C c), ?_⟩
  rw [comp_assoc]
  have hf : (X-C c).comp (F c) = X^2 := by simp [F]
  rw [hf, even_factor p h]

theorem peel_edge {c d : ℂ} {p q a : P} (h : Edge c d p q)
    (ha : p = a.comp (F c)) : q = a^2+C d := by
  apply comp_F_injective c
  change q.comp (F c) = (a^2+C d).comp (F c)
  rw [h, ha]
  simp

theorem odd_target_square {c d : ℂ} {p q : P} (h : Edge c d p q)
    (ho : OddP p) : ∃ u : P, q-C d = (X-C c)*u^2 := by
  obtain ⟨a,ha⟩ := odd_factor p ho
  refine ⟨a.comp (X-C c), ?_⟩
  apply comp_F_injective c
  change (q-C d).comp (F c) = ((X-C c)*(a.comp (X-C c))^2).comp (F c)
  have hf : (X-C c).comp (F c) = X^2 := by simp [F]
  calc
    (q-C d).comp (F c) = p^2 := by rw [sub_comp,h,C_comp,add_sub_cancel_right]
    _ = (X*a.comp (X^2))^2 := by rw [ha]
    _ = ((X-C c)*(a.comp (X-C c))^2).comp (F c) := by
      rw [mul_comp,pow_comp,comp_assoc,hf]
      ring

/-- The next odd chart has precisely the two square-factor fibers over
opposite marked values.  No classical decomposition theorem is assumed. -/
theorem odd_target_pair {c d : ℂ} {p q : P} (h : Edge c d p q)
    (hp : OddP p) (hq : OddP q) :
    ∃ u v : P, q-C d = (X-C c)*u^2 ∧ q+C d = (X+C c)*v^2 := by
  obtain ⟨u,hu⟩ := odd_target_square h hp
  refine ⟨u,u.comp (-X),hu,?_⟩
  have e := congrArg (fun a : P => a.comp (-X)) hu
  change (q-C d).comp (-X) = ((X-C c)*u^2).comp (-X) at e
  rw [sub_comp, hq, C_comp, mul_comp, sub_comp, X_comp, C_comp, pow_comp] at e
  linear_combination -e

theorem edge_eval {c d : ℂ} {p q : P} (h : Edge c d p q) (z : ℂ) :
    q.eval (z^2+c) = (p.eval z)^2+d := by
  have e := congrArg (fun a : P => a.eval z) h
  simpa [F,eval_comp] using e

theorem edge_derivative_eval {c d : ℂ} {p q : P} (h : Edge c d p q) (z : ℂ) :
    z*q.derivative.eval (z^2+c) = p.eval z*p.derivative.eval z := by
  have e := congrArg derivative h
  rw [derivative_comp,derivative_add,derivative_C,add_zero,derivative_pow] at e
  have hf : (F c).derivative = C (2:ℂ)*X := by simp [F,derivative_pow]
  rw [hf] at e
  have ev := congrArg (fun a : P => a.eval z) e
  simp [F,eval_comp] at ev
  linear_combination (1/2:ℂ)*ev

end
end PolynomialClockDelay
