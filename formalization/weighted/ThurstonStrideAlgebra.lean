import Mathlib

/-! Normalized nested quadratic cover polynomials. The variable is the square
of the innermost coordinate; q absorbs its possible rescaling. -/

namespace ThurstonStride

open Polynomial
noncomputable section

def blockPoly : (ℕ → ℂ) → ℕ → ℂ → Polynomial ℂ
  | a, 0, q => C (a 0*q)*X+1
  | a, k+1, q => C (a 0)*(blockPoly (fun i => a (i+1)) k q)^2+1

theorem blockPoly_degree (a : ℕ → ℂ) (k : ℕ) (q : ℂ)
    (ha : ∀ i ≤ k, a i ≠ 0) (hq : q ≠ 0) :
    (blockPoly a k q).natDegree = 2^k := by
  induction k generalizing a with
  | zero =>
      rw [blockPoly, ← C_1, natDegree_add_C,
        natDegree_C_mul (mul_ne_zero (ha 0 (by omega)) hq), natDegree_X, pow_zero]
  | succ k ih =>
      rw [blockPoly, ← C_1, natDegree_add_C, natDegree_C_mul (ha 0 (by omega)),
        natDegree_pow, ih (fun i => a (i+1)) (fun i hi => ha (i+1) (by omega)), pow_succ]
      omega

theorem blockPoly_eval_scale (a : ℕ → ℂ) (k : ℕ) (q u : ℂ) :
    (blockPoly a k q).eval u = (blockPoly a k 1).eval (q*u) := by
  induction k generalizing a with
  | zero => simp [blockPoly]; ring
  | succ k ih =>
      simp only [blockPoly, eval_add, eval_mul, eval_C, eval_pow, eval_one]
      rw [ih]

/-- A nonconstant normalized square shell cannot be a nontrivial scalar
multiple of another such shell. The residual proportionality of the inner
polynomials is explicit, including its possible sign. -/
theorem scaled_shell (a b s : ℂ) (P Q : Polynomial ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hP : 0 < P.natDegree)
    (he : C a*P^2+1 = C s*(C b*Q^2+1)) :
    s = 1 ∧ ∃ v : ℂ, v ≠ 0 ∧ P = C v*Q ∧ a*v^2=b := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (s*b/a) (by norm_num : 0 < (2:ℕ))
  have hvn : v ≠ 0 := by
    intro hz
    have h := div_ne_zero (mul_ne_zero hs hb) ha
    exact h (by simpa [hz] using hv.symm)
  have hcoef : a*v^2=s*b := by rw [hv]; field_simp
  have hc : C a*(C v)^2 = C s*C b := by
    rw [← map_pow, ← map_mul, hcoef, map_mul]
  have hf : C a*((P-C v*Q)*(P+C v*Q)) = C (s-1) := by
    calc
      _ = C a*P^2-(C a*(C v)^2)*Q^2 := by ring
      _ = C a*P^2-C s*C b*Q^2 := by rw [hc]
      _ = C s-1 := by linear_combination he
      _ = C (s-1) := by simp
  have hs1 : s = 1 := by
    by_contra hn
    have hr : C (s-1) ≠ (0 : Polynomial ℂ) := by
      exact C_ne_zero.mpr (sub_ne_zero.mpr hn)
    have hprod : (P-C v*Q)*(P+C v*Q) ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hf
      exact hr hf.symm
    have hL : P-C v*Q ≠ 0 := by intro hz; simp [hz] at hprod
    have hR : P+C v*Q ≠ 0 := by intro hz; simp [hz] at hprod
    have hd := congrArg natDegree hf
    rw [natDegree_C_mul ha,natDegree_mul hL hR,natDegree_C] at hd
    have hadd : (P-C v*Q)+(P+C v*Q) = C 2*P := by
      rw [C_ofNat]
      ring
    have hle := natDegree_add_le (P-C v*Q) (P+C v*Q)
    rw [hadd,natDegree_C_mul (by norm_num : (2:ℂ) ≠ 0)] at hle
    omega
  have hzero : C a*((P-C v*Q)*(P+C v*Q)) = 0 := by simpa [hs1] using hf
  have hfact := (mul_eq_zero.mp hzero).resolve_left (by simp [ha])
  rcases mul_eq_zero.mp hfact with hL|hR
  · exact ⟨hs1,v,hvn,sub_eq_zero.mp hL,by simpa [hs1] using hcoef⟩
  · refine ⟨hs1,-v,neg_ne_zero.mpr hvn,?_,?_⟩
    · have hh : P = -(C v*Q) := by linear_combination hR
      simpa using hh
    · simpa [hs1] using hcoef

/-- Peeling all normalized shells recovers the outer scale and all
coefficients except for the explicit rescaling of the innermost square. -/
theorem blockPoly_scaled_rigidity (k : ℕ) (a b : ℕ → ℂ) (p q s : ℂ)
    (ha : ∀ i ≤ k, a i ≠ 0) (hb : ∀ i ≤ k, b i ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (he : blockPoly a k p = C s * blockPoly b k q) :
    s = 1 ∧ (∀ i < k, a i = b i) ∧ a k*p=b k*q := by
  induction k generalizing a b s with
  | zero =>
      have h0 := congrArg (Polynomial.eval (0:ℂ)) he
      have hs1 : s=1 := by simpa [blockPoly] using h0.symm
      have h1 := congrArg (Polynomial.eval (1:ℂ)) he
      have hlast : a 0*p=b 0*q := by
        simp [blockPoly,hs1] at h1
        linear_combination h1
      exact ⟨hs1,by omega,hlast⟩
  | succ k ih =>
      have hda := blockPoly_degree (fun i=>a (i+1)) k p
        (fun i hi=>ha (i+1) (by omega)) hp
      have hpos : 0 < (blockPoly (fun i=>a (i+1)) k p).natDegree := by
        rw [hda]; positivity
      obtain ⟨hs1,v,hv,hin,hhead⟩ := scaled_shell (a 0) (b 0) s
        (blockPoly (fun i=>a (i+1)) k p) (blockPoly (fun i=>b (i+1)) k q)
        (ha 0 (by omega)) (hb 0 (by omega)) hs hpos (by simpa only [blockPoly] using he)
      obtain ⟨hv1,hrest,hlast⟩ := ih (fun i=>a (i+1)) (fun i=>b (i+1)) v
        (fun i hi=>ha (i+1) (by omega)) (fun i hi=>hb (i+1) (by omega)) hv hin
      refine ⟨hs1,?_,hlast⟩
      intro i hi
      cases i with
      | zero => simpa [hv1] using hhead
      | succ i => exact hrest i (by omega)

theorem blockPoly_congr (k : ℕ) (a b : ℕ → ℂ) (p q : ℂ)
    (h : ∀ i ≤ k, a i = b i) (hp : p=q) :
    blockPoly a k p = blockPoly b k q := by
  subst q
  induction k generalizing a b with
  | zero => simp [blockPoly,h 0 (by omega)]
  | succ k ih =>
      simp only [blockPoly]
      rw [h 0 (by omega),ih (fun i=>a (i+1)) (fun i=>b (i+1))
        (fun i hi=>h (i+1) (by omega))]

#print axioms scaled_shell
#print axioms blockPoly_scaled_rigidity
end
end ThurstonStride
