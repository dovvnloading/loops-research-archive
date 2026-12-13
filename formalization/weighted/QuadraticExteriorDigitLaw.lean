import QuadraticExteriorArithmetic
import QuadraticCriticalDigitCoefficients

/-!
# Exact binary denominator law for every exterior logarithmic-derivative jet

The strict binary carry estimate makes the linear derivative term dominate
all other terms of the integer Newton identity by at least one factor of two.
-/

namespace QuadraticExteriorDigitLaw

open QuadraticExteriorArithmetic QuadraticExteriorBinaryWeights
open QuadraticCriticalDigitCoefficients LoopsQuadraticTransversality
open PowerSeries

noncomputable section
set_option maxHeartbeats 1500000

theorem reversePoly_reflect (m : ℕ) :
    reversePoly m = (orbitPoly (m+1)).reflect (2^m) := by
  induction m with
  | zero => simp [reversePoly,orbitPoly]
  | succ m ih =>
    have hd : (orbitPoly (m+1)).natDegree ≤ 2^m :=
      (orbitPoly_monic_degree m).2.le
    have hs : (2:ℕ)^(m+1)=2^m+2^m := by rw [pow_succ]; omega
    have hp : ((orbitPoly (m+1))^2).reflect (2^(m+1)) =
        ((orbitPoly (m+1)).reflect (2^m))^2 := by
      simpa only [hs,pow_two] using
        (Polynomial.reflect_mul (orbitPoly (m+1)) (orbitPoly (m+1)) hd hd)
    have hrev : Polynomial.revAt (2^(m+1)) 1 = gap m := by
      have hpos : 0 < (2:ℕ)^(m+1) := by positivity
      rw [Polynomial.revAt_le (by omega : 1 ≤ (2:ℕ)^(m+1))]
      have hh := gap_add_one m
      omega
    have hx : (Polynomial.X : Polynomial ℤ).reflect (2^(m+1)) =
        Polynomial.X^gap m := by
      simpa only [pow_one,hrev] using
        (Polynomial.reflect_monomial (R := ℤ) (2^(m+1)) 1)
    rw [reversePoly,ih]
    change ((orbitPoly (m+1)).reflect (2^m))^2+Polynomial.X^gap m =
      (orbitPoly (m+1)^2+Polynomial.X).reflect (2^(m+1))
    rw [Polynomial.reflect_add,hp,hx]

theorem predecessor_weight_bound (m k : ℕ) (hk : 0 < k) (hl : k < 2^m) :
    weight (k-1)+1 ≤ m := by
  have hc := weight_complement m (k-1) (by omega)
  have he : 2^m-1-(k-1)=2^m-k := by omega
  rw [he] at hc
  have hh := weight_pos (show 0 < 2^m-k by omega)
  omega

theorem rev_coeff_oddScale (m k : ℕ) (hk : 0 < k) (hl : k < 2^m) :
    OddScale (m-1-weight (k-1)) (coeff k (rev m)) := by
  rw [rev_eq_coe,Polynomial.coeff_coe,reversePoly_reflect,
    Polynomial.coeff_reflect,Polynomial.revAt_le hl.le]
  have hc := weight_complement m (k-1) (by omega)
  rw [show 2^m-1-(k-1)=2^m-k by omega] at hc
  have hpos : 0 < 2^m-k := by omega
  have hp := weight_pos hpos
  have he : weight (2^m-k)-1=m-1-weight (k-1) := by omega
  rw [← he]
  exact critical_coeff_oddScale m (2^m-k) hpos (by omega)

theorem euler_coeff (f : ZSeries) (k : ℕ) :
    coeff k (euler f) = coeff k f * (k:ℤ) := by
  cases k with
  | zero => simp [euler]
  | succ k =>
    rw [euler,mul_comm,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_derivative]
    simp

theorem jet_coeff_zero (m : ℕ) : coeff 0 (logJet m)=0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [logJet,euler]

theorem rev_mul_logJet (m : ℕ) : rev m * logJet m = euler (rev m) := by
  unfold logJet
  calc
    _ = euler (rev m) * (rev m * invRev m) := by ring
    _ = _ := by rw [rev_inv,mul_one]

theorem euler_coeff_oddScale (m k : ℕ) (hk : 0 < k) (hl : k < 2^m) :
    OddScale (m-weight k) (coeff k (euler (rev m))) := by
  obtain ⟨v,u,hv,hw⟩ := weight_factor k hk
  have hK : OddScale v (k:ℤ) := by
    refine ⟨(u:ℤ),?_⟩
    exact_mod_cast hv
  have hpre := predecessor_weight_bound m k hk hl
  have hwt := weight_bound m k hl
  have he : m-1-weight (k-1)+v=m-weight k := by omega
  rw [euler_coeff,← he]
  exact oddScale_mul (rev_coeff_oddScale m k hk hl) hK

/-- Exact integer Newton-sum parity, at every positive index below the
degree of the actual forward critical polynomial. -/
theorem jet_coeff_oddScale (m k : ℕ) (hk : 0 < k) (hl : k < 2^m) :
    OddScale (m-weight k) (coeff k (logJet m)) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let e : ℕ := m-weight k
    let f : ℕ×ℕ → ℤ := fun p => coeff p.1 (rev m) * coeff p.2 (logJet m)
    have hwt := weight_bound m k hl
    have hd : (2:ℤ)^(e+1) ∣
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0,k), f p := by
      apply Finset.dvd_sum
      rintro ⟨i,j⟩ hp
      have hm := Finset.mem_erase.mp hp
      have hsum : i+j=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hm.2
      have hi : 0 < i := by
        by_contra h
        have hi0 : i=0 := by omega
        have hjk : j=k := by omega
        exact hm.1 (by simp [hi0,hjk])
      by_cases hj : j=0
      · simp [f,hj,jet_coeff_zero]
      · have hjp : 0 < j := Nat.pos_of_ne_zero hj
        have hil : i < 2^m := by omega
        have hjl : j < 2^m := by omega
        have hcarry := carry_strict m (i-1) j (by omega)
        rw [show i-1+j+1=k by omega] at hcarry
        have hiw := predecessor_weight_bound m i hi hil
        have hjw := weight_bound m j hjl
        have hle : e+1 ≤ (m-1-weight (i-1))+(m-weight j) := by
          dsimp [e]
          omega
        exact (power_dvd_power hle).trans
          (oddScale_dvd (oddScale_mul (rev_coeff_oddScale m i hi hil)
            (ih j (by omega) hjp hjl)))
    have hmain : OddScale e (coeff k (euler (rev m))) :=
      euler_coeff_oddScale m k hk hl
    have h0 : coeff 0 (rev m)=1 := by
      rw [coeff_zero_eq_constantCoeff_apply,rev_const]
    have hprod := congrArg (fun p : ZSeries => coeff k p) (rev_mul_logJet m)
    change coeff k (rev m * logJet m) = coeff k (euler (rev m)) at hprod
    rw [PowerSeries.coeff_mul] at hprod
    change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p = coeff k (euler (rev m)) at hprod
    have hmem : (0,k) ∈ Finset.HasAntidiagonal.antidiagonal k := Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
    have hsum := Finset.sum_erase_add (Finset.HasAntidiagonal.antidiagonal k) f hmem
    have hf0 : f (0,k)=coeff k (logJet m) := by simp [f,h0]
    rw [hf0,hprod] at hsum
    obtain ⟨u,hu⟩ := hmain
    obtain ⟨v,hv⟩ := hd
    rw [pow_succ] at hv
    change OddScale e (coeff k (logJet m))
    refine ⟨u-v,?_⟩
    linear_combination hsum + hu - hv

/-- The reduced denominator is exactly the power of two indexed by binary
digit weight, not just by the logarithmic band. -/
theorem limitCoeff_digit_fraction (k : ℕ) (hk : 0 < k) :
    ∃ u : ℤ, limitCoeff k = ((2*u+1 : ℤ):ℚ)/(2:ℚ)^weight k := by
  let m := k+1
  have hm : k < 2^m := by
    have h := index_lt_gap k
    have h' := gap_add_one k
    dsimp [m]
    omega
  have hs : k < gap m := by
    change k < gap (k+1)
    exact lt_trans (Nat.lt_succ_self k) (index_lt_gap (k+1))
  obtain ⟨u,hu⟩ := jet_coeff_oddScale m k hk hm
  refine ⟨u,?_⟩
  rw [limitCoeff_eq m k hs,normCoeff,hu,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have hwt := weight_bound m k hm
  have hp : (2:ℚ)^m=(2:ℚ)^(m-weight k)*(2:ℚ)^weight k := by
    rw [← pow_add,Nat.sub_add_cancel hwt]
  rw [hp]
  field_simp

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem limitCoeff_digit_law (k : ℕ) (hk : 0 < k) :
    padicNorm 2 (limitCoeff k) = (2:ℚ)^weight k := by
  obtain ⟨u,hu⟩ := limitCoeff_digit_fraction k hk
  have ho : ¬(2:ℤ) ∣ 2*u+1 := by
    rintro ⟨v,hv⟩
    omega
  have hn : padicNorm 2 ((2*u+1 : ℤ):ℚ)=1 :=
    (padicNorm.int_eq_one_iff (p:=2) _).2 ho
  rw [hu,padicNorm.div,hn,padicNorm_two_pow,one_div,← inv_pow]
  norm_num

theorem limitCoeff_ne_zero (k : ℕ) (hk : 0 < k) : limitCoeff k ≠ 0 := by
  intro hz
  have h := limitCoeff_digit_law k hk
  rw [hz,padicNorm.zero] at h
  exact (pow_ne_zero _ (by norm_num : (2:ℚ)≠0)) h.symm

/-- Group consecutive integers into even/odd pairs. -/
theorem sum_range_pairs (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range (2*N), f k =
      ∑ k ∈ Finset.range N, (f (2*k)+f (2*k+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=(2*N+1)+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

/-- Exact partition function of the binary denominator weights, including
the convention weight(0)=0. q is any natural moment exponent. -/
theorem weight_partition_sum (m q : ℕ) :
    ∑ k ∈ Finset.range (2^m), (2:ℕ)^(q*weight k) = (1+2^q)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (2:ℕ)^(m+1)=2*2^m by rw [pow_succ]; ring,
      sum_range_pairs]
    calc
      _ = ∑ k ∈ Finset.range (2^m), (1+2^q)*2^(q*weight k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [weight_even,weight_odd,Nat.mul_add,pow_add,Nat.mul_one]
        ring
      _ = _ := by rw [← Finset.mul_sum,ih,pow_succ]; ring

end
end QuadraticExteriorDigitLaw
