import QuadraticExteriorBinaryWeights
import QuadraticCriticalTransversality

/-!
# All coefficients of the genuine quadratic critical-return polynomials

A weighted divisibility class is multiplicatively closed by binary digit
subadditivity. A sparse auxiliary template proves the exact coefficient
parity without a partition-counting argument.
-/

namespace QuadraticCriticalDigitCoefficients

open Polynomial QuadraticExteriorBinaryWeights LoopsQuadraticTransversality
noncomputable section
set_option maxHeartbeats 1200000

/-- Coefficientwise divisibility by the power of two specified by its binary index. -/
def Good (p : ℤ[X]) : Prop := ∀ k, (2:ℤ)^weight k ∣ p.coeff k

theorem good_zero : Good 0 := by
  intro k
  simp

theorem good_add {p q : ℤ[X]} (hp : Good p) (hq : Good q) : Good (p+q) := by
  intro k
  rw [Polynomial.coeff_add]
  exact dvd_add (hp k) (hq k)

theorem good_sub {p q : ℤ[X]} (hp : Good p) (hq : Good q) : Good (p-q) := by
  intro k
  rw [Polynomial.coeff_sub]
  exact dvd_sub (hp k) (hq k)

theorem power_dvd_power {a b : ℕ} (h : a ≤ b) : (2:ℤ)^a ∣ (2:ℤ)^b := by
  refine ⟨(2:ℤ)^(b-a), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le h]

theorem good_mul {p q : ℤ[X]} (hp : Good p) (hq : Good q) : Good (p*q) := by
  intro k
  rw [Polynomial.coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hij
  have hij' : i+j=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hw : weight k ≤ weight i + weight j := by
    rw [← hij']
    exact weight_add_le i j
  apply (power_dvd_power hw).trans
  obtain ⟨a,ha⟩ := hp i
  obtain ⟨b,hb⟩ := hq j
  refine ⟨a*b, ?_⟩
  change p.coeff i * q.coeff j = _
  rw [ha,hb,pow_add]
  ring

theorem good_double {p : ℤ[X]} (hp : Good p) : Good (2*p) := by
  simpa only [two_mul] using good_add hp hp

theorem good_two_monomial (m : ℕ) : Good (2 * (X:ℤ[X])^(2^m)) := by
  intro k
  by_cases h : k=2^m
  · subst k
    simp
  · simp [Polynomial.coeff_X_pow,h]

/-- T_m = (prod_{j<m} (1+2 X^(2^j)) - 1)/2, expressed without division. -/
def template : ℕ → ℤ[X]
  | 0 => 0
  | m+1 => template m + X^(2^m) + 2*X^(2^m)*template m

def model (m : ℕ) : ℤ[X] := template m + X^(2^m)

/-- The three congruences are maintained simultaneously. No general closure
claim for dividing a weighted product by two is needed. -/
theorem template_invariants (m : ℕ) :
    Good (2*template m) ∧ Good (2*(template m)^2) ∧
    Good ((template m)^2-template m+X-X^(2^m)) := by
  induction m with
  | zero => simpa [template] using
      (show Good (0:ℤ[X]) ∧ Good (0:ℤ[X]) ∧ Good (0:ℤ[X]) from
        ⟨good_zero, good_zero, good_zero⟩)
  | succ m ih =>
    let T : ℤ[X] := template m
    let y : ℤ[X] := X^(2^m)
    have hT : Good (2*T) := ih.1
    have hTT : Good (2*T^2) := ih.2.1
    have hD : Good (T^2-T+X-y) := ih.2.2
    have hy : Good (2*y) := good_two_monomial m
    have hyPow : (X:ℤ[X])^(2^(m+1))=y^2 := by
      rw [pow_succ, pow_mul]
    have hyy : Good (2*y^2) := by
      rw [← hyPow]
      exact good_two_monomial (m+1)
    have h4y : Good (4*y) := by
      rw [show (4:ℤ[X])*y=2*(2*y) by ring]
      exact good_double hy
    have h4yy : Good (4*y^2) := by
      rw [show (4:ℤ[X])*y^2=2*(2*y^2) by ring]
      exact good_double hyy
    have ht : template (m+1) = T+y+2*y*T := rfl
    rw [ht, hyPow]
    constructor
    · rw [show 2*(T+y+2*y*T)=2*T+2*y+(2*y)*(2*T) by ring]
      exact good_add (good_add hT hy) (good_mul hy hT)
    constructor
    · rw [show 2*(T+y+2*y*T)^2 =
        2*T^2+2*y^2+(2*y)*(2*T)+(4*y)*(2*T^2)+
        (4*y^2)*(2*T^2)+(4*y^2)*(2*T) by ring]
      exact good_add (good_add (good_add (good_add
        (good_add hTT hyy) (good_mul hy hT)) (good_mul h4y hTT))
        (good_mul h4yy hTT)) (good_mul h4yy hT)
    · rw [show (T+y+2*y*T)^2-(T+y+2*y*T)+X-y^2 =
        (T^2-T+X-y)+(2*y)*(2*T^2)+(2*y^2)*(2*T^2)+(2*y^2)*(2*T) by ring]
      exact good_add (good_add (good_add hD (good_mul hy hTT))
        (good_mul hyy hTT)) (good_mul hyy hT)

theorem model_double_good (m : ℕ) : Good (2*model m) := by
  unfold model
  rw [mul_add]
  exact good_add (template_invariants m).1 (good_two_monomial m)

theorem model_defect_good (m : ℕ) : Good ((model m)^2+X-model (m+1)) := by
  have he : (X:ℤ[X])^(2^(m+1))=((X:ℤ[X])^(2^m))^2 := by
    rw [pow_succ, pow_mul]
  have h : (model m)^2+X-model (m+1) =
      (template m)^2-template m+X-X^(2^m) := by
    simp only [model,template,he]
    ring
  rw [h]
  exact (template_invariants m).2.2

/-- The genuine orbit recurrence is congruent, in the digit-weighted
filtration, to the model with explicit coefficients. -/
theorem orbit_error_good (m : ℕ) : Good (orbitPoly (m+1)-model m) := by
  induction m with
  | zero =>
    have h : orbitPoly (0+1)-model 0 = 0 := by simp [orbitPoly,model,template]
    rw [h]
    exact good_zero
  | succ m ih =>
    change Good (orbitPoly (m+1)^2+X-model (m+1))
    rw [show orbitPoly (m+1)^2+X-model (m+1) =
      (orbitPoly (m+1)-model m)*(orbitPoly (m+1)-model m) +
      (2*model m)*(orbitPoly (m+1)-model m) +
      ((model m)^2+X-model (m+1)) by ring]
    exact good_add (good_add (good_mul ih ih) (good_mul (model_double_good m) ih))
      (model_defect_good m)

theorem template_coeff (m k : ℕ) :
    (template m).coeff k = if 0<k ∧ k<2^m then (2:ℤ)^(weight k-1) else 0 := by
  induction m generalizing k with
  | zero =>
    have h : ¬(0<k ∧ k<2^0) := by norm_num; omega
    rw [if_neg h]
    simp [template]
  | succ m ih =>
    rw [template,Polynomial.coeff_add,Polynomial.coeff_add,
      Polynomial.coeff_X_pow, mul_assoc,Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_pow_mul', ih k, ih (k-2^m),pow_succ]
    have hp : 0 < (2:ℕ)^m := by positivity
    by_cases hlo : k < 2^m
    · have hne : k≠2^m := by omega
      have hnle : ¬2^m≤k := by omega
      have hhi : k<2^m*2 := by omega
      simp [hlo,hne,hnle,hhi]
    · have hle : 2^m≤k := by omega
      by_cases heq : k=2^m
      · subst k
        have hhi : (2:ℕ)^m<2^m*2 := by omega
        simp [hp,hhi]
      · have hpos : 0<k := by omega
        have hpos' : 0<k-2^m := by omega
        by_cases hhi : k<2^m*2
        · have hsmall : k-2^m<2^m := by omega
          have hwt : weight k=weight (k-2^m)+1 := by
            calc
              weight k = weight (2^m+(k-2^m)) := by
                rw [Nat.add_sub_of_le hle]
              _ = _ := weight_top m (k-2^m) hsmall
          have hwpos := weight_pos hpos'
          have he : weight k-1=(weight (k-2^m)-1)+1 := by omega
          simp only [hlo, false_and, and_false, if_false, heq, hle, if_true,
            hpos', hsmall, true_and, hpos, hhi, zero_add]
          rw [he,pow_succ]
          ring
        · have hnsmall : ¬k-2^m<2^m := by omega
          simp [hlo,heq,hle,hhi,hnsmall]

theorem model_coeff (m k : ℕ) (hk : 0<k) (hl : k≤2^m) :
    (model m).coeff k = (2:ℤ)^(weight k-1) := by
  rw [model,Polynomial.coeff_add,template_coeff,Polynomial.coeff_X_pow]
  by_cases heq : k=2^m
  · subst k
    simp
  · have hlt : k<2^m := by omega
    simp [hk,hlt,heq]

/-- Exact odd numerator after removing the prescribed power of two. -/
def OddScale (e : ℕ) (z : ℤ) : Prop :=
  ∃ u : ℤ, z=(2:ℤ)^e*(2*u+1)

theorem critical_coeff_oddScale (m k : ℕ) (hk : 0<k) (hl : k≤2^m) :
    OddScale (weight k-1) ((orbitPoly (m+1)).coeff k) := by
  obtain ⟨u,hu⟩ := orbit_error_good m k
  rw [Polynomial.coeff_sub,model_coeff m k hk hl] at hu
  have hw := weight_pos hk
  have he : (2:ℤ)^weight k=(2:ℤ)^(weight k-1)*2 := by
    conv_lhs => rw [show weight k=weight k-1+1 by omega,pow_succ]
  rw [he] at hu
  refine ⟨u,?_⟩
  linear_combination hu

theorem oddScale_mul {e f : ℕ} {a b : ℤ} (ha : OddScale e a) (hb : OddScale f b) :
    OddScale (e+f) (a*b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨2*u*v+u+v, ?_⟩
  rw [hu,hv,pow_add]
  ring

theorem oddScale_dvd {e : ℕ} {z : ℤ} (h : OddScale e z) : (2:ℤ)^e ∣ z := by
  obtain ⟨u,hu⟩ := h
  exact ⟨2*u+1,hu⟩

end
end QuadraticCriticalDigitCoefficients
