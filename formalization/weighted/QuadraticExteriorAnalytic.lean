import QuadraticExteriorComplex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Analytic transfer for the stabilized exterior series

The finite rational functions are the genuine reciprocal critical-polynomial
logarithmic derivatives. Their Taylor series are identified exactly. On an
open neighborhood of zero, a locally uniform limit of these holomorphic
functions has the stabilized Taylor series and hence no nonzero polynomial
relation. The existence of the actual parameter Böttcher uniformization and
the classical normalized-root limit are distinct analytic inputs, identified
in the written note, not assumptions about the conclusion's coefficients.
-/

namespace QuadraticExteriorAnalytic

open PowerSeries Filter Set
open QuadraticExteriorArithmetic QuadraticExteriorDigitLaw
open QuadraticExteriorGauss QuadraticExteriorComplex
open scoped Topology

noncomputable section
set_option maxHeartbeats 1500000

def Taylor (f : ℂ → ℂ) : CSeries :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem Taylor_coeff (f : ℂ → ℂ) (n : ℕ) :
    coeff n (Taylor f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  simp [Taylor]

theorem Taylor_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : Taylor f = Taylor g := by
  ext n
  rw [Taylor_coeff,Taylor_coeff,h.iteratedDeriv_eq n]

theorem Taylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Taylor (fun z => f z+g z)=Taylor f+Taylor g := by
  ext n
  rw [map_add,Taylor_coeff,Taylor_coeff,Taylor_coeff,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

theorem Taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Taylor (fun z => f z*g z)=Taylor f*Taylor g := by
  ext n
  rw [Taylor_coeff,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Taylor_coeff]
  have hil : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hfac : (n.choose i : ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ) =
      (n.factorial:ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hil
  have h0 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0)*hfac

theorem Taylor_const (a : ℂ) : Taylor (fun _ => a) = C a := by
  ext n
  rw [Taylor_coeff,iteratedDeriv_const,coeff_C]
  split_ifs with h
  · subst n
    simp
  · simp

theorem Taylor_pow_id (m : ℕ) : Taylor (fun z : ℂ => z^m) = X^m := by
  ext n
  rw [Taylor_coeff,iteratedDeriv_fun_pow_zero,PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst n
    exact div_self (by exact_mod_cast Nat.factorial_ne_zero m)
  · simp

theorem Taylor_scale (a : ℂ) (f : ℂ → ℂ) :
    Taylor (fun z => a*f z) = C a*Taylor f := by
  ext n
  rw [Taylor_coeff,iteratedDeriv_const_mul_field,coeff_C_mul,Taylor_coeff,mul_div_assoc]

theorem Taylor_deriv (f : ℂ → ℂ) :
    Taylor (deriv f) = PowerSeries.derivative ℂ (Taylor f) := by
  ext n
  rw [Taylor_coeff,← iteratedDeriv_succ',PowerSeries.coeff_derivative,Taylor_coeff]
  have h : ((n+1).factorial:ℂ) = (n+1:ℂ)*(n.factorial:ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  rw [h]
  have h0 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

theorem polynomial_analytic (p : Polynomial ℂ) :
    AnalyticAt ℂ (fun z => p.eval z) 0 :=
  (AnalyticOnNhd.eval_polynomial p) _ (by simp)

theorem Taylor_polynomial (p : Polynomial ℂ) :
    Taylor (fun z => p.eval z) = (p:CSeries) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Polynomial.coe_add]
    rw [Taylor_add (polynomial_analytic p) (polynomial_analytic q),hp,hq]
  | monomial m a =>
    simp only [Polynomial.eval_monomial,Polynomial.coe_monomial]
    rw [Taylor_scale,Taylor_pow_id,PowerSeries.C_mul_X_pow_eq_monomial]

def reverseFun (m : ℕ) (z : ℂ) : ℂ :=
  ((reversePoly m).map (Int.castRingHom ℂ)).eval z

theorem reverseFun_analytic (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (reverseFun m) z :=
  (AnalyticOnNhd.eval_polynomial ((reversePoly m).map (Int.castRingHom ℂ))) _ (by simp)

/-- The actual critical orbit, in the reciprocal parameter coordinate. -/
theorem reverseFun_actual (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    reverseFun m z = z^(2^m:ℕ) * LoopsQuadraticTransversality.orbit z⁻¹ (m+1) := by
  have h := reverse_eval m z hz
  simpa [reverseFun,Polynomial.aeval_def,Polynomial.eval_map] using h

def zEmbed (f : ZSeries) : CSeries :=
  PowerSeries.map (Int.castRingHom ℂ) f

theorem Taylor_reverse (m : ℕ) : Taylor (reverseFun m) = zEmbed (rev m) := by
  unfold reverseFun
  rw [Taylor_polynomial,rev_eq_coe]
  ext n
  simp [zEmbed,Polynomial.coeff_coe]

theorem reverseFun_zero (m : ℕ) : reverseFun m 0 = 1 := by
  have h := congrArg (coeff (R := ℂ) 0) (Taylor_reverse m)
  simpa [Taylor_coeff,iteratedDeriv_zero,zEmbed,coeff_zero_eq_constantCoeff_apply,
    rev_const] using h

theorem zEmbed_derivative (f : ZSeries) :
    zEmbed (PowerSeries.derivative ℤ f) = PowerSeries.derivative ℂ (zEmbed f) := by
  ext n
  simp [zEmbed,PowerSeries.coeff_derivative]

theorem zEmbed_euler (f : ZSeries) :
    zEmbed (euler f) = X*PowerSeries.derivative ℂ (zEmbed f) := by
  simp [zEmbed,euler,← zEmbed_derivative]

def rawJetFun (m : ℕ) (z : ℂ) : ℂ := z*deriv (reverseFun m) z/reverseFun m z

theorem rawJetFun_analytic (m : ℕ) : AnalyticAt ℂ (rawJetFun m) 0 := by
  unfold rawJetFun
  exact (analyticAt_id.mul (reverseFun_analytic m 0).deriv).div
    (reverseFun_analytic m 0) (by rw [reverseFun_zero]; norm_num)

theorem Taylor_rawJet (m : ℕ) : Taylor (rawJetFun m)=zEmbed (logJet m) := by
  have hrev := reverseFun_analytic m 0
  have hn : ∀ᶠ z in 𝓝 (0:ℂ), reverseFun m z ≠ 0 :=
    hrev.continuousAt.eventually_ne (by rw [reverseFun_zero]; norm_num)
  have he : (fun z => reverseFun m z*rawJetFun m z) =ᶠ[𝓝 (0:ℂ)]
      (fun z => z*deriv (reverseFun m) z) := by
    filter_upwards [hn] with z hz
    unfold rawJetFun
    field_simp
    ring
  have ht := Taylor_congr he
  rw [Taylor_mul hrev (rawJetFun_analytic m),Taylor_mul analyticAt_id hrev.deriv,
    Taylor_deriv,Taylor_reverse] at ht
  have hx : Taylor (fun z:ℂ => z) = X := by
    simpa using Taylor_pow_id 1
  rw [hx,← zEmbed_euler] at ht
  have hp : zEmbed (rev m)*zEmbed (logJet m)=zEmbed (euler (rev m)) := by
    unfold zEmbed
    rw [← map_mul,rev_mul_logJet]
  have hr : zEmbed (rev m) ≠ 0 := by
    intro hz
    have h := congrArg (constantCoeff (R := ℂ)) hz
    simpa [zEmbed,← coeff_zero_eq_constantCoeff_apply,rev_const,
      coeff_zero_eq_constantCoeff_apply] using h
  exact mul_left_cancel₀ hr (ht.trans hp.symm)

def normalizedJet (m : ℕ) (z : ℂ) : ℂ := rawJetFun m z/(2:ℂ)^m

theorem normalizedJet_coeff (m n : ℕ) :
    coeff n (Taylor (normalizedJet m)) = (normCoeff m n:ℂ) := by
  have h : Taylor (normalizedJet m) =
      C ((2:ℂ)^m)⁻¹*zEmbed (logJet m) := by
    have he : normalizedJet m = fun z => ((2:ℂ)^m)⁻¹*rawJetFun m z := by
      funext z
      simp [normalizedJet,div_eq_mul_inv,mul_comm]
    rw [he,Taylor_scale,Taylor_rawJet]
  rw [h,coeff_C_mul]
  simp [zEmbed,normCoeff,div_eq_mul_inv,mul_comm]

/-- Derivatives of locally uniform limits on an open set converge locally
uniformly, at every finite order. -/
theorem iteratedDeriv_locallyUniform {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ m, DifferentiableOn ℂ (F m) U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun m => iteratedDeriv n (F m))
      (iteratedDeriv n f) atTop U := by
  have hd : ∀ n m, DifferentiableOn ℂ (iteratedDeriv n (F m)) U := by
    intro n
    induction n with
    | zero => intro m; simpa only [iteratedDeriv_zero] using hF m
    | succ n ih =>
      intro m
      rw [iteratedDeriv_succ]
      exact (ih m).deriv hU
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hlim
  | succ n ih =>
    simpa only [iteratedDeriv_succ,Function.comp_def] using
      ih.deriv (Filter.Eventually.of_forall (hd n)) hU

/-- A locally uniform holomorphic limit of the genuine normalized reciprocal
critical-polynomial jets has precisely the stabilized rational Taylor
coefficients. No hypothesis about those coefficients is imposed. -/
theorem Taylor_limit {U : Set ℂ} (hU : IsOpen U) (h0 : (0:ℂ) ∈ U)
    {F : ℂ → ℂ} (hd : ∀ m, DifferentiableOn ℂ (normalizedJet m) U)
    (hlim : TendstoLocallyUniformlyOn normalizedJet F atTop U) :
    Taylor F = complexExterior := by
  ext n
  have h := (iteratedDeriv_locallyUniform hU hd hlim n).tendsto_at h0
  have ht : Tendsto (fun m => coeff n (Taylor (normalizedJet m))) atTop
      (𝓝 (coeff n (Taylor F))) := by
    simpa only [Taylor_coeff] using h.div_const (n.factorial:ℂ)
  have he : ∀ᶠ m in (atTop:Filter ℕ),
      coeff n (Taylor (normalizedJet m)) = (limitCoeff n:ℂ) := by
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    rw [normalizedJet_coeff,← limitCoeff_eq m n
      (lt_of_lt_of_le (index_lt_gap n) (gap_strict.monotone (by omega)))]
  have hc : Tendsto (fun m => coeff n (Taylor (normalizedJet m))) atTop
      (𝓝 (limitCoeff n:ℂ)) := tendsto_const_nhds.congr' (he.mono fun _ hh => hh.symm)
  have hEq := tendsto_nhds_unique ht hc
  simpa [complexExterior,embed,exterior] using hEq

end
end QuadraticExteriorAnalytic
