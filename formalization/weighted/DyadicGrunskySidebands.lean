import Mathlib
import QuadraticCriticalTransversality

/-!
# Dyadic Faber sideband algebra

The polynomial coefficients below are those of the normalized quadratic
inverse Böttcher germ w*B_c(w⁻²), with B_c(t²)=B_c(t)^2+c*t.
The analytic parameter/dynamical identification and harmonic-measure
inputs are separate written proofs. This module proves the exact
coefficient algebra, leading-coefficient lower bound, finite-support
band separation and finite-sum spectral limit/energy transfer.
-/
namespace DyadicGrunskySidebands

open Polynomial Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Triangular coefficient construction, using only structural recursion.
The stage indexed by n has computed all coefficients through n. -/
def stage : ℕ → ℕ → ℚ[X]
  | 0 => fun j => if j=0 then 1 else 0
  | n+1 => fun j => if j=n+1 then
      C (1/2) * ((if (n+1)%2=0 then stage n ((n+1)/2) else 0) -
        (∑ i ∈ range n, stage n (i+1)*stage n (n-i)) -
        (if n=0 then X else 0))
    else stage n j

def dyn (k : ℕ) : ℚ[X] := stage k k

theorem stage_agrees (n j : ℕ) (hj : j ≤ n) : stage n j = dyn j := by
  induction n with
  | zero =>
    have h : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j=n+1
    · subst j
      rfl
    · simp only [stage, if_neg h]
      exact ih (by omega)

theorem dyn_zero : dyn 0 = 1 := by simp [dyn,stage]

theorem dyn_succ (n : ℕ) :
    dyn (n+1) = C (1/2) *
      ((if (n+1)%2=0 then dyn ((n+1)/2) else 0) -
        (∑ i ∈ range n, dyn (i+1)*dyn (n-i)) -
        (if n=0 then X else 0)) := by
  change stage (n+1) (n+1) = _
  simp only [stage, if_pos rfl, ite_true]
  rw [stage_agrees n ((n+1)/2) (by omega)]
  have h : (∑ i ∈ range n, stage n (i+1)*stage n (n-i)) =
      ∑ i ∈ range n, dyn (i+1)*dyn (n-i) := by
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    rw [stage_agrees n (i+1) (by omega),stage_agrees n (n-i) (by omega)]
  rw [h]

theorem dyn_one : dyn 1 = C (-1/2)*X := by
  rw [show (1:ℕ)=0+1 by rfl,dyn_succ]
  norm_num

/-- No later harmonic can contribute a positive Laurent mode above
its own polynomial degree. -/
theorem dyn_degree (k : ℕ) : (dyn k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [dyn_zero]
    | succ n =>
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro r hr
      rw [dyn_succ,Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_sub]
      have hh : (if (n+1)%2=0 then dyn ((n+1)/2) else 0 : ℚ[X]).coeff r = 0 := by
        split_ifs with h
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            ((ih _ (by omega)).trans_lt (by omega))
        · simp
      have hs : (∑ i ∈ range n, dyn (i+1)*dyn (n-i)).coeff r = 0 := by
        rw [Polynomial.finsetSum_coeff]
        apply sum_eq_zero
        intro i hi
        have hin := mem_range.mp hi
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hd := Polynomial.natDegree_mul_le (p := dyn (i+1)) (q := dyn (n-i))
        have h1 := ih (i+1) (by omega)
        have h2 := ih (n-i) (by omega)
        omega
      have hx : (if n=0 then (X:ℚ[X]) else 0).coeff r = 0 := by
        split_ifs with h
        · have hr' : r ≠ 1 := by omega
          simp [Polynomial.coeff_X,hr'.symm]
        · simp
      rw [hh,hs,hx]
      ring

/-- Evaluated polynomial coefficients satisfy the true scalar quadratic
Böttcher coefficient recursion. -/
theorem eval_dyn_succ (c : ℂ) (n : ℕ) :
    aeval c (dyn (n+1)) = (1/2:ℂ) *
      ((if (n+1)%2=0 then aeval c (dyn ((n+1)/2)) else 0) -
        (∑ i ∈ range n, aeval c (dyn (i+1))*aeval c (dyn (n-i))) -
        (if n=0 then c else 0)) := by
  rw [dyn_succ]
  by_cases h : (n+1)%2=0 <;> by_cases hz : n=0 <;>
    simp [h,hz,map_sum,Polynomial.aeval_C,Polynomial.aeval_X] <;> norm_num

theorem eval_dyn_unique (c : ℂ) (a : ℕ → ℂ) (h0 : a 0=1)
    (hs : ∀ n : ℕ, a (n+1) = (1/2:ℂ) *
      ((if (n+1)%2=0 then a ((n+1)/2) else 0) -
        (∑ i ∈ range n, a (i+1)*a (n-i)) - (if n=0 then c else 0))) :
    ∀ k, a k = aeval c (dyn k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa [dyn_zero] using h0
    | succ n =>
      rw [hs,eval_dyn_succ,ih ((n+1)/2) (by omega)]
      have he : (∑ i ∈ range n, a (i+1)*a (n-i)) =
          ∑ i ∈ range n, aeval c (dyn (i+1))*aeval c (dyn (n-i)) := by
        apply sum_congr rfl
        intro i hi
        have hh := mem_range.mp hi
        rw [ih (i+1) (by omega),ih (n-i) (by omega)]
      rw [he]

def top (k : ℕ) : ℚ := (dyn k).coeff k

theorem top_zero : top 0=1 := by simp [top,dyn_zero]

theorem top_one : top 1=-(1/2:ℚ) := by norm_num [top,dyn_one]

/-- The leading coefficient recurrence drops the lower degree
Böttcher term. It is exactly the square-root series recurrence. -/
theorem top_succ (n : ℕ) :
    2*top (n+1) = -(∑ i ∈ range n, top (i+1)*top (n-i)) -
      (if n=0 then 1 else 0) := by
  unfold top
  rw [dyn_succ,Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_sub]
  have hh : (if (n+1)%2=0 then dyn ((n+1)/2) else 0 : ℚ[X]).coeff (n+1) = 0 := by
    split_ifs with h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((dyn_degree _).trans_lt (by omega))
    · simp
  have hsum : (∑ i ∈ range n, dyn (i+1)*dyn (n-i)).coeff (n+1) =
      ∑ i ∈ range n, (dyn (i+1)).coeff (i+1)*(dyn (n-i)).coeff (n-i) := by
    rw [Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have hin := mem_range.mp hi
    have he : i+1+(n-i)=n+1 := by omega
    have h := Polynomial.coeff_mul_add_eq_of_natDegree_le
      (dyn_degree (i+1)) (dyn_degree (n-i))
    rwa [he] at h
  have hx : (if n=0 then (X:ℚ[X]) else 0).coeff (n+1) = (if n=0 then 1 else 0) := by
    by_cases h : n=0
    · subst n
      simp
    · have hn : n+1≠1 := by omega
      simp [h,Polynomial.coeff_X,hn]
  rw [hh,hsum,hx]
  ring

def leadingSeries : PowerSeries ℚ := PowerSeries.mk top

theorem leadingSeries_square : leadingSeries^2 = 1-PowerSeries.X := by
  ext k
  cases k with
  | zero =>
    simp [leadingSeries,pow_two,PowerSeries.coeff_mul,top_zero,PowerSeries.coeff_X]
  | succ n =>
    rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [leadingSeries,PowerSeries.coeff_mk]
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    simp only [Nat.sub_self,top_zero,one_mul,mul_one,Nat.sub_zero]
    have h : (∑ i ∈ range n, top (i+1)*top (n+1-(i+1))) =
        ∑ i ∈ range n, top (i+1)*top (n-i) := by
      apply sum_congr rfl
      intro i hi
      rw [show n+1-(i+1)=n-i by omega]
    rw [h, map_sub,PowerSeries.coeff_one,PowerSeries.coeff_X]
    have he := top_succ n
    by_cases hn : n=0
    · subst n
      norm_num [top_one]
    · have hn' : n+1≠1 := by omega
      simp [hn,hn'] at he ⊢
      linarith

theorem leading_deriv :
    (PowerSeries.C (2:ℚ)) * leadingSeries *
      PowerSeries.derivative ℚ leadingSeries = -1 := by
  have h := congrArg (PowerSeries.derivative ℚ) leadingSeries_square
  have hC : PowerSeries.C (2:ℚ) = (2:PowerSeries ℚ) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  rw [hC]
  simpa [PowerSeries.derivative_pow,show (2:ℕ)-1=1 by decide,mul_assoc] using h

theorem leading_linear_identity :
    PowerSeries.C (2:ℚ) * (1-PowerSeries.X) *
      PowerSeries.derivative ℚ leadingSeries = -leadingSeries := by
  rw [← leadingSeries_square]
  calc
    _ = leadingSeries * (PowerSeries.C (2:ℚ) * leadingSeries *
        PowerSeries.derivative ℚ leadingSeries) := by ring
    _ = _ := by rw [leading_deriv]; ring

theorem top_linear (k : ℕ) :
    2*((k:ℚ)+2)*top (k+2) = (2*(k:ℚ)+1)*top (k+1) := by
  have h := leading_linear_identity
  have he : PowerSeries.C (2:ℚ) * (1-PowerSeries.X) *
      PowerSeries.derivative ℚ leadingSeries =
      PowerSeries.C (2:ℚ) * (PowerSeries.derivative ℚ leadingSeries -
        PowerSeries.X * PowerSeries.derivative ℚ leadingSeries) := by ring
  rw [he] at h
  have hc := congrArg (PowerSeries.coeff (R := ℚ) (k+1)) h
  simp only [PowerSeries.coeff_C_mul,map_sub,map_neg,PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative,leadingSeries,PowerSeries.coeff_mk] at hc
  push_cast at hc
  linarith

theorem top_negative (k : ℕ) : top (k+1)<0 := by
  induction k with
  | zero => norm_num [top_one]
  | succ k ih =>
    have h := top_linear k
    have hp : 0 < (2:ℚ)*(k:ℚ)+1 := by positivity
    have hq : 0 < (2:ℚ)*((k:ℚ)+2) := by positivity
    have hn := mul_neg_of_pos_of_neg hp ih
    have he : top (k+2)<0 := by
      apply neg_of_mul_neg_right ?_ hq.le
      rw [h]
      exact hn
    exact he

/-- A squared-coefficient identity, convenient for avoiding square
roots and factorial asymptotics in the finite lower bound. -/
def topWeight (k : ℕ) : ℚ :=
  ((k:ℚ)+1)^2*(2*(k:ℚ)+1)*(top (k+1))^2

theorem topWeight_zero : topWeight 0=1/4 := by norm_num [topWeight,top_one]

theorem topWeight_step (k : ℕ) :
    topWeight (k+1) = (1-1/(4*((k:ℚ)+1)^2))*topWeight k := by
  have h := top_linear k
  have hp : ((k:ℚ)+2) ≠ 0 := by positivity
  have hq : ((k:ℚ)+1) ≠ 0 := by positivity
  have he : top (k+2) = (2*(k:ℚ)+1)*top (k+1)/(2*((k:ℚ)+2)) := by
    apply (eq_div_iff (by positivity : (2*((k:ℚ)+2))≠0)).2
    linarith
  unfold topWeight
  push_cast
  rw [show k+1+1=k+2 by omega,he]
  field_simp
  <;> ring

theorem topWeight_lower (k : ℕ) :
    (1+1/((k:ℚ)+1))/8 ≤ topWeight k := by
  induction k with
  | zero => norm_num [topWeight_zero]
  | succ k ih =>
    rw [topWeight_step]
    push_cast
    let x : ℚ := (k:ℚ)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℚ) k]
    have hx0 : 0 < x := by linarith
    have hfac : 0 ≤ 1-1/(4*x^2) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < 4*x^2)).2
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left ih hfac
    have hscalar : (1+1/(x+1))/8 ≤ (1-1/(4*x^2))*((1+1/x)/8) := by
      have hx1 : x+1 ≠ 0 := by positivity
      have hxne : x ≠ 0 := hx0.ne'
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 3*x+1 by positivity)]
    change (1+1/(x+1))/8 ≤ (1-1/(4*x^2))*topWeight k
    exact hscalar.trans hmul

theorem topWeight_uniform (k : ℕ) : (1/8:ℚ) ≤ topWeight k := by
  have h := topWeight_lower k
  have hp : 0 ≤ 1/((k:ℚ)+1) := by positivity
  linarith

theorem leading_energy_floor (k : ℕ) :
    (1:ℚ)/(8*((k:ℚ)+1)^2) ≤ (2*(k:ℚ)+1)*(top (k+1))^2 := by
  apply (div_le_iff₀ (by positivity : 0 < 8*((k:ℚ)+1)^2)).2
  have h := topWeight_uniform k
  unfold topWeight at h
  nlinarith

/-! ## Spectral band separation and limits -/

def sidebandIndex (d k : ℕ) (j : ℤ) : ℤ :=
  (2*(k:ℤ)-1)*(d:ℤ)+j

theorem later_band_zero (a : ℕ → ℤ → ℂ)
    (hs : ∀ (l : ℕ) (j : ℤ), j < -(l:ℤ) → a l j=0)
    {d k l : ℕ} (hkl : k<l) (hd : 0<d) {j : ℤ}
    (hclock : j+(k:ℤ)+1 < 2*(d:ℤ)) :
    a l (sidebandIndex d k j-(2*(l:ℤ)-1)*(d:ℤ))=0 := by
  apply hs
  unfold sidebandIndex
  have hl : (k:ℤ)+1 ≤ l := by exact_mod_cast (Nat.succ_le_iff.mpr hkl)
  have hd' : (1:ℤ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd)
  have hnon := mul_nonneg (show 0 ≤ (l:ℤ)-(k:ℤ)-1 by omega)
    (show 0 ≤ 2*(d:ℤ)-1 by omega)
  nlinarith

/-- Exact finite coefficient readout (only the positive harmonic
indices are included). -/
def readout (a : ℕ → ℤ → ℂ) (d K : ℕ) (m : ℤ) : ℂ :=
  ∑ i ∈ range K, a (i+1) (m-(2*((i:ℤ)+1)-1)*(d:ℤ))

def band (a : ℕ → ℤ → ℂ) (d k : ℕ) (j : ℤ) : ℂ :=
  readout a d k (sidebandIndex d k j)

theorem readout_cut (a : ℕ → ℤ → ℂ)
    (hs : ∀ (l : ℕ) (j : ℤ), j < -(l:ℤ) → a l j=0)
    {d k K : ℕ} (hkK : k≤K) (hd : 0<d) {j : ℤ}
    (hclock : j+(k:ℤ)+1 < 2*(d:ℤ)) :
    readout a d K (sidebandIndex d k j)=band a d k j := by
  unfold readout band
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hkK)
  intro i hi hin
  have hki : k < i+1 := by
    have hh : ¬ i<k := by simpa using hin
    omega
  have h := later_band_zero a hs hki hd hclock
  push_cast at h
  exact h

theorem band_succ (a : ℕ → ℤ → ℂ) (d k : ℕ) (j : ℤ) :
    band a d (k+1) j =
      a (k+1) j + ∑ i ∈ range k, a (i+1) (j+2*((k:ℤ)-(i:ℤ))*(d:ℤ)) := by
  unfold band readout sidebandIndex
  rw [Finset.sum_range_succ]
  push_cast
  have he : (2*((k:ℤ)+1)-1)*(d:ℤ)+j -
      (2*((k:ℤ)+1)-1)*(d:ℤ) = j := by ring
  rw [he,add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  ring

theorem band_tendsto (a : ℕ → ℤ → ℂ)
    (hdecay : ∀ l, Tendsto (a l) atTop (𝓝 0))
    (k : ℕ) (j : ℤ) :
    Tendsto (fun d : ℕ => band a d (k+1) j) atTop (𝓝 (a (k+1) j)) := by
  have hterm (i : ℕ) (hi : i ∈ range k) :
      Tendsto (fun d : ℕ => a (i+1) (j+2*((k:ℤ)-(i:ℤ))*(d:ℤ))) atTop (𝓝 0) := by
    apply (hdecay (i+1)).comp
    apply tendsto_atTop.2
    intro b
    have hik : (i:ℤ)<k := by exact_mod_cast mem_range.mp hi
    have hp : 1 ≤ 2*((k:ℤ)-(i:ℤ)) := by omega
    filter_upwards [eventually_ge_atTop ((b-j).toNat)] with d hd
    have hdc : ((b-j).toNat:ℤ) ≤ d := by exact_mod_cast hd
    have hdn : 0 ≤ (d:ℤ) := by positivity
    have hh : b-j ≤ ((b-j).toNat:ℤ) := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2*((k:ℤ)-(i:ℤ))-1 by omega) hdn]
  have hsum : Tendsto (fun d : ℕ => ∑ i ∈ range k,
      a (i+1) (j+2*((k:ℤ)-(i:ℤ))*(d:ℤ))) atTop (𝓝 0) := by
    have hh := tendsto_finset_sum (range k) (fun i hi => hterm i hi)
    simpa using hh
  have hc : Tendsto (fun _ : ℕ => a (k+1) j) atTop (𝓝 (a (k+1) j)) := tendsto_const_nhds
  have h := hc.add hsum
  simpa only [band_succ,add_zero] using h

/-- Independent finite-row energy saturation: a finite set of identified
sidebands of total mass close to one leaves correspondingly little
energy for all other modes. No claim about their physical identification
is encoded in this elementary accounting lemma. -/
theorem complement_energy_le {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (hs : s ⊆ t) (p : ι → ℝ) (hpos : ∀ i, 0 ≤ p i)
    (hbudget : ∑ i ∈ t, p i ≤ 1) {ε : ℝ}
    (hcaptured : 1-ε ≤ ∑ i ∈ s, p i) :
    ∑ i ∈ t\s, p i ≤ ε := by
  have he := Finset.sum_sdiff hs (f := p)
  linarith

theorem fixed_packet_limit {ι : Type*} (s : Finset ι) (e : ℕ → ι → ℝ) (p : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun n => e n i) atTop (𝓝 (p i))) :
    Tendsto (fun n => ∑ i ∈ s, e n i) atTop (𝓝 (∑ i ∈ s, p i)) :=
  tendsto_finset_sum s h

theorem clock_band_injective {d K J : ℕ} (hd : J<d)
    {k l : ℕ} {j q : ℤ} (hk : k≤K) (hl : l≤K)
    (hj : |j| ≤ (J:ℤ)) (hq : |q| ≤ (J:ℤ))
    (he : sidebandIndex d k j=sidebandIndex d l q) :
    k=l ∧ j=q := by
  have hJ : (J:ℤ)<d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℤ) := by positivity
  rw [abs_le] at hj hq
  unfold sidebandIndex at he
  have hkl : k=l := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hi : (k:ℤ)+1 ≤ l := by exact_mod_cast Nat.succ_le_iff.mpr hlt
      have hp := mul_nonneg (show 0≤(l:ℤ)-(k:ℤ)-1 by omega) hd0
      nlinarith
    · have hi : (l:ℤ)+1 ≤ k := by exact_mod_cast Nat.succ_le_iff.mpr hlt
      have hp := mul_nonneg (show 0≤(k:ℤ)-(l:ℤ)-1 by omega) hd0
      nlinarith
  subst l
  exact ⟨rfl,by linarith⟩

end
end DyadicGrunskySidebands
