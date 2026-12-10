import QuadraticCriticalTransversality
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Exact arithmetic of the exterior logarithmic derivative

Integer reciprocal critical-return polynomials give an exact dyadic
coefficient staircase. The complex analytic identification of their limiting
normalized logarithmic derivative is stated and proved separately in NOTE.md.
-/

namespace QuadraticExteriorArithmetic

noncomputable section
open PowerSeries
set_option maxHeartbeats 800000

abbrev ZSeries := PowerSeries ℤ

def gap : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * gap n + 1

theorem gap_add_one (n : ℕ) : gap n + 1 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [gap]
    rw [pow_succ, ← ih]
    omega

theorem gap_pos (n : ℕ) : 0 < gap n := by
  cases n <;> simp [gap] <;> omega

theorem gap_strict : StrictMono gap := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := gap_pos n
  simp only [gap]
  omega

theorem index_lt_gap (n : ℕ) : n < gap n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [gap]
    omega

def reversePoly : ℕ → Polynomial ℤ
  | 0 => 1
  | n+1 => reversePoly n ^ 2 + Polynomial.X ^ gap n

def rev : ℕ → ZSeries
  | 0 => 1
  | n+1 => rev n ^ 2 + X ^ gap n

theorem rev_eq_coe (n : ℕ) : rev n = (reversePoly n : ZSeries) := by
  induction n with
  | zero => simp [rev, reversePoly]
  | succ n ih => simp [rev, reversePoly, ih, PowerSeries.coe_pow]

/-- This is the reciprocal of the genuine complex critical-return polynomial,
not an unrelated formal series. -/
theorem reverse_eval (n : ℕ) (t : ℂ) (ht : t ≠ 0) :
    Polynomial.aeval t (reversePoly n) =
      t ^ (2^n : ℕ) * LoopsQuadraticTransversality.orbit t⁻¹ (n+1) := by
  induction n with
  | zero => simp [reversePoly, LoopsQuadraticTransversality.orbit, ht]
  | succ n ih =>
    have hp : t ^ (2^(n+1) : ℕ) = (t ^ (2^n : ℕ)) ^ 2 := by
      rw [show (2:ℕ)^(n+1) = 2^n * 2 from pow_succ 2 n, pow_mul]
    have hg : t ^ gap n = t ^ (2^(n+1) : ℕ) * t⁻¹ := by
      rw [← gap_add_one n, pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    change Polynomial.aeval t (reversePoly n ^ 2 + Polynomial.X ^ gap n) =
      t ^ (2^(n+1) : ℕ) *
        (LoopsQuadraticTransversality.orbit t⁻¹ (n+1) ^ 2 + t⁻¹)
    simp only [map_add, map_pow, Polynomial.aeval_X, ih]
    rw [hg, hp]
    ring

theorem rev_const (n : ℕ) : constantCoeff (rev n) = 1 := by
  induction n with
  | zero => simp [rev]
  | succ n ih =>
    simp [rev, ih, Nat.ne_of_gt (gap_pos n)]

def invRev (n : ℕ) : ZSeries := invOfUnit (rev n) 1

theorem rev_inv (n : ℕ) : rev n * invRev n = 1 := by
  unfold invRev
  apply mul_invOfUnit
  simpa using rev_const n

theorem invRev_const (n : ℕ) : constantCoeff (invRev n) = 1 := by
  simp [invRev]

def euler (f : ZSeries) : ZSeries := X * PowerSeries.derivative ℤ f

theorem euler_add (f g : ZSeries) :
    euler (f + g) = euler f + euler g := by
  simp [euler, mul_add]

theorem euler_sq (f : ZSeries) :
    euler (f ^ 2) = 2 * f * euler f := by
  simp [euler, PowerSeries.derivative_pow] <;> ring

theorem euler_Xpow (k : ℕ) :
    euler ((X : ZSeries)^k) = (k : ZSeries) * X^k := by
  cases k with
  | zero => simp [euler]
  | succ k =>
    simp only [euler, PowerSeries.derivative_pow, Nat.succ_sub_one,
      PowerSeries.derivative_X, mul_one]
    rw [pow_succ]
    ring

def logJet (n : ℕ) : ZSeries := euler (rev n) * invRev n

def stepFactor (n : ℕ) : ZSeries :=
  ((gap n : ZSeries) * rev n - 2 * euler (rev n)) *
    invRev n * invRev (n+1)

/-- The complete change of logarithmic derivatives factors at the first
possible new coefficient. -/
theorem jet_step (n : ℕ) :
    logJet (n+1) - 2 * logJet n = X ^ gap n * stepFactor n := by
  have he : euler (rev (n+1)) =
      2 * rev n * euler (rev n) + (gap n : ZSeries) * X ^ gap n := by
    rw [rev, euler_add, euler_sq, euler_Xpow]
  calc
    _ = (euler (rev (n+1)) * invRev (n+1)) * (rev n * invRev n) -
        (2 * euler (rev n) * invRev n) * (rev (n+1) * invRev (n+1)) := by
      simp only [rev_inv, mul_one, logJet]
      ring
    _ = (euler (rev (n+1)) * rev n - 2 * euler (rev n) * rev (n+1)) *
        invRev n * invRev (n+1) := by ring
    _ = _ := by
      rw [he, show rev (n+1) = rev n ^ 2 + X ^ gap n from rfl]
      unfold stepFactor
      ring

theorem stepFactor_const (n : ℕ) : constantCoeff (stepFactor n) = (gap n : ℤ) := by
  simp [stepFactor, euler, rev_const, invRev_const]

theorem jet_coeff_below (n k : ℕ) (hk : k < gap n) :
    coeff k (logJet (n+1)) = 2 * coeff k (logJet n) := by
  have h := congrArg (fun f : ZSeries => coeff k f) (jet_step n)
  change coeff k (logJet (n+1) - 2 * logJet n) =
    coeff k (X ^ gap n * stepFactor n) at h
  simp only [map_sub, two_mul, map_add, coeff_X_pow_mul',
    if_neg (Nat.not_le.mpr hk)] at h
  omega

theorem jet_coeff_first (n : ℕ) :
    coeff (gap n) (logJet (n+1)) =
      2 * coeff (gap n) (logJet n) + (gap n : ℤ) := by
  have h := congrArg (fun f : ZSeries => coeff (gap n) f) (jet_step n)
  change coeff (gap n) (logJet (n+1) - 2 * logJet n) =
    coeff (gap n) (X ^ gap n * stepFactor n) at h
  simp only [map_sub, two_mul, map_add, coeff_X_pow_mul', le_refl, if_true,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, stepFactor_const] at h
  omega

def normCoeff (n k : ℕ) : ℚ := ((coeff k (logJet n) : ℤ) : ℚ) / (2:ℚ)^n

theorem normCoeff_step (n k : ℕ) (hk : k < gap n) :
    normCoeff (n+1) k = normCoeff n k := by
  unfold normCoeff
  rw [jet_coeff_below n k hk, Int.cast_mul, Int.cast_ofNat, pow_succ]
  field_simp <;> ring

theorem stable_add (n r k : ℕ) (hk : k < gap n) :
    normCoeff (n+r) k = normCoeff n k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hh : k < gap (n+r) :=
      lt_of_lt_of_le hk (gap_strict.monotone (by omega))
    rw [Nat.add_succ, normCoeff_step (n+r) k hh, ih]

/-- A total definition of the stabilized rational coefficient. -/
def limitCoeff (k : ℕ) : ℚ := normCoeff (k+1) k

theorem limitCoeff_eq (n k : ℕ) (hk : k < gap n) :
    limitCoeff k = normCoeff n k := by
  have h : k < gap (k+1) := by
    have hh := index_lt_gap (k+1)
    omega
  calc
    _ = normCoeff ((k+1)+n) k := (stable_add (k+1) n k h).symm
    _ = normCoeff (n+(k+1)) k := by rw [Nat.add_comm (k+1) n]
    _ = _ := stable_add n (k+1) k hk

theorem gap_odd (n : ℕ) : ∃ b : ℤ, (gap n : ℤ) = 2*b+1 := by
  have hn := gap_add_one n
  rw [pow_succ] at hn
  have hz : (gap n : ℤ) + 1 = (2:ℤ)^n * 2 := by exact_mod_cast hn
  refine ⟨(2:ℤ)^n - 1, ?_⟩
  omega

/-- At every new clock the denominator is sharp: the numerator is odd. -/
theorem limitCoeff_odd_numerator (n : ℕ) :
    ∃ a : ℤ, limitCoeff (gap n) = ((2*a+1 : ℤ) : ℚ) / (2:ℚ)^(n+1) := by
  rw [limitCoeff_eq (n+1) (gap n) (gap_strict (Nat.lt_succ_self n))]
  obtain ⟨b, hb⟩ := gap_odd n
  refine ⟨coeff (gap n) (logJet n)+b, ?_⟩
  have hh : coeff (gap n) (logJet (n+1)) =
      2 * (coeff (gap n) (logJet n)+b)+1 := by
    rw [jet_coeff_first, hb]
    ring
  rw [normCoeff, hh]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem padicNorm_two_pow (n : ℕ) :
    padicNorm 2 ((2:ℚ)^n) = (1/2:ℚ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicNorm.mul, ih, pow_succ]
    have hh : padicNorm 2 (2:ℚ) = 1/2 := by
      simpa using (padicNorm.padicNorm_p (p := 2) (by decide))
    rw [hh]

theorem limitCoeff_norm_bound (n k : ℕ) (hk : k < gap n) :
    padicNorm 2 (limitCoeff k) ≤ (2:ℚ)^n := by
  rw [limitCoeff_eq n k hk, normCoeff, padicNorm.div, padicNorm_two_pow]
  calc
    padicNorm 2 ((coeff k (logJet n) : ℤ) : ℚ) / (1/2:ℚ)^n ≤ 1 / (1/2:ℚ)^n :=
      div_le_div_of_nonneg_right (padicNorm.of_int (p := 2) (coeff k (logJet n))) (by positivity)
    _ = (2:ℚ)^n := by rw [one_div, ← inv_pow]; norm_num

theorem limitCoeff_norm_peak (n : ℕ) :
    padicNorm 2 (limitCoeff (gap n)) = (2:ℚ)^(n+1) := by
  obtain ⟨a, ha⟩ := limitCoeff_odd_numerator n
  have hodd : ¬ (2:ℤ) ∣ 2*a+1 := by
    rintro ⟨b, hb⟩
    omega
  have hnorm : padicNorm 2 ((2*a+1 : ℤ) : ℚ) = 1 :=
    (padicNorm.int_eq_one_iff (p := 2) _).2 hodd
  rw [ha, padicNorm.div, hnorm, padicNorm_two_pow]
  rw [one_div, ← inv_pow]
  norm_num

/-- Every positive coefficient lies in one of the consecutive sharp bands. -/
theorem gap_band (k : ℕ) (hk : 0 < k) :
    ∃ n, gap n ≤ k ∧ k < gap (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      exact ⟨0, by decide, by decide⟩
    · obtain ⟨n, hl, hu⟩ := ih (Nat.pos_of_ne_zero hz)
      by_cases hh : k+1 < gap (n+1)
      · exact ⟨n, by omega, hh⟩
      · have hEq : k+1 = gap (n+1) := by omega
        refine ⟨n+1, hEq.ge, ?_⟩
        rw [hEq]
        exact gap_strict (show n+1 < n+1+1 by omega)

/-- Subexponential upper envelope, with exact spikes given above. -/
theorem limitCoeff_norm_linear (k : ℕ) (hk : 0 < k) :
    padicNorm 2 (limitCoeff k) ≤ (k : ℚ) + 1 := by
  obtain ⟨n, hl, hu⟩ := gap_band k hk
  have hh : (2:ℕ)^(n+1) ≤ k+1 := by
    rw [← gap_add_one n]
    omega
  exact (limitCoeff_norm_bound (n+1) k hu).trans (by exact_mod_cast hh)

theorem weighted_peak (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (hk : 0 < k) :
    ∃ n, (padicNorm 2 (limitCoeff k) : ℝ) * r^k ≤
      (padicNorm 2 (limitCoeff (gap n)) : ℝ) * r^(gap n) := by
  obtain ⟨n, hl, hu⟩ := gap_band k hk
  refine ⟨n, ?_⟩
  have hb : (padicNorm 2 (limitCoeff k) : ℝ) ≤
      (padicNorm 2 (limitCoeff (gap n)) : ℝ) := by
    exact_mod_cast (show padicNorm 2 (limitCoeff k) ≤
      padicNorm 2 (limitCoeff (gap n)) by
      rw [limitCoeff_norm_peak]
      exact limitCoeff_norm_bound (n+1) k hu)
  have hp : r^k ≤ r^(gap n) := by
    calc
      _ = r^(gap n) * r^(k-gap n) := by rw [← pow_add, Nat.add_sub_of_le hl]
      _ ≤ r^(gap n) * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ hr hr1) (pow_nonneg hr _)
      _ = _ := mul_one _
  exact mul_le_mul hb hp (pow_nonneg hr _) (by exact_mod_cast padicNorm.nonneg (p := 2) _)

end
end QuadraticExteriorArithmetic
