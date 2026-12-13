import NecklaceArithmeticClock
import AlgebraicNecklaces
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Phase fields and the cost of forgetting the complex embedding

The first part uses the actual reduced critical-polynomial root sets.
The second part proves an Archimedean energy inequality for the actual
algebraic root differences, using the field norm, not an assumed product.
-/
namespace NecklacePhaseField

open Polynomial Function
open scoped BigOperators
open NecklaceArithmeticClock LoopsQuadraticTransversality AlgebraicNecklaces
noncomputable section
set_option maxHeartbeats 1500000

section Residue
variable (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K]

def squareMap (x : K) : K := x^2

def clock (k : ℕ) (x : K) : K := (squareMap K)^[k] x

theorem clock_power (k : ℕ) (x : K) :
    clock K k x=x^(2^k) := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    change (squareMap K)^[k+1] x=_
    rw [Function.iterate_succ_apply']
    change (clock K k x)^2=_
    rw [ih,show (2:ℕ)^(k+1)=2^k*2 from pow_succ 2 k,pow_mul]

theorem clock_add (a b : ℕ) (x : K) :
    clock K (a+b) x=clock K b (clock K a x) := by
  simp only [clock_power]
  rw [show (2:ℕ)^(a+b)=2^a*2^b by rw [pow_add],pow_mul]

theorem clock_injective (f : ℕ) : Function.Injective (clock K f) := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact (show Function.Injective (squareMap K) from frobenius_inj K 2).iterate f

theorem clock_preserves (n f : ℕ) {x : K} (hx : x ∈ rootsAt K n) :
    clock K f x ∈ rootsAt K n := by
  rw [mem_roots_at,clock_power]
  exact trace_iterated_stability K (n+1) f x ((mem_roots_at K n x).mp hx)

theorem root_clock_period (n : ℕ) {x : K} (hx : x ∈ rootsAt K n) :
    IsPeriodicPt (squareMap K) (n+1) x := by
  change clock K (n+1) x=x
  rw [clock_power]
  exact trace_root_clock K (n+1) x ((mem_roots_at K n x).mp hx)

/-- The actual full trace-zero root set at iteration n+1 has
Frobenius order exactly n+1 for n≥2. -/
theorem root_clock_order (n f : ℕ) (hn : 2 ≤ n)
    (hfix : ∀ x ∈ rootsAt K n, clock K f x=x) : n+1 ∣ f := by
  classical
  let g := Nat.gcd (n+1) f
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hge : g≤n+1 := Nat.gcd_le_left _ (by omega)
  let p : K[X] := X^(2^g)-X
  have hgt : 1<(2:ℕ)^g := by
    simpa using Nat.pow_lt_pow_right (a := 2) (by decide) hg
  have hd : p.natDegree=2^g := by
    dsimp [p]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_X, natDegree_X_pow] using hgt),
      natDegree_X_pow]
  have hp : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hd
    exact (Nat.ne_of_gt (by positivity : 0<(2:ℕ)^g)) hd.symm
  have hsub : rootsAt K n ⊆ p.roots.toFinset := by
    intro x hx
    have h1 := root_clock_period K n hx
    have h2 : IsPeriodicPt (squareMap K) f x := hfix x hx
    have h3 : clock K g x=x := h1.gcd h2
    rw [clock_power] at h3
    rw [Multiset.mem_toFinset,mem_roots hp]
    change p.eval x=0
    simp [p,h3]
  have hcard := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le p.roots)
  have hpow : (2:ℕ)^n ≤ 2^g := by
    rw [roots_at_card] at hcard
    exact hcard.trans ((p.card_roots').trans_eq hd)
  have hnle : n≤g := by
    by_contra! hh
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hh)) hpow
  have hdiv : g ∣ n+1 := Nat.gcd_dvd_left _ _
  have hEq : g=n+1 := by
    rcases (show g=n ∨ g=n+1 by omega) with he|he
    · rw [he] at hdiv
      have hbad : n ∣ 1 := by
        simpa using Nat.dvd_sub hdiv (dvd_refl n)
      have hb := Nat.le_of_dvd (by decide : 0<1) hbad
      omega
    · exact he
  have hh : g∣f := Nat.gcd_dvd_right _ _
  rwa [hEq] at hh

theorem equivariant_power_transfer (n f k : ℕ) (F : K → K)
    (he : ∀ x ∈ rootsAt K n, F (clock K f x)=clock K f (F x))
    {x : K} (hx : x ∈ rootsAt K n) :
    F (clock K (f*k) x)=clock K (f*k) (F x) := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    rw [Nat.mul_succ,clock_add,clock_add,
      he _ (clock_preserves K n _ hx),ih]

/-- A surjective adjacent descent commuting with the f-th Frobenius
forces the entire parent root set to be fixed by that Frobenius. -/
theorem adjacent_parent_fixed (n f : ℕ) (F : K → K)
    (he : ∀ x ∈ rootsAt K (n+1), F (clock K f x)=clock K f (F x))
    (hs : ∀ y ∈ rootsAt K n, ∃ x ∈ rootsAt K (n+1), F x=y) :
    ∀ y ∈ rootsAt K n, clock K f y=y := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hs y hy
  have hxfix : clock K (f*(n+2)) x=x :=
    (root_clock_period K (n+1) hx).const_mul f
  have ht := equivariant_power_transfer K (n+1) f (n+2) F he hx
  rw [hxfix,hxy] at ht
  have h1 : IsPeriodicPt (squareMap K) (f*(n+2)) y := ht.symm
  have h2 : IsPeriodicPt (squareMap K) (f*(n+1)) y :=
    (root_clock_period K n hy).const_mul f
  have hh := h1.sub h2
  rwa [show f*(n+2)-f*(n+1)=f by
    rw [show n+2=(n+1)+1 by omega,Nat.mul_succ,Nat.add_sub_cancel_left]] at hh

/-- At-most-two fibers are expressed by the impossibility of three
distinct source points with the same parent. -/
def TwoFibers (S : Finset K) (F : K → K) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F x=F y → F x=F z →
    x=y ∨ x=z ∨ y=z

theorem child_clock_squared_fixed (n f : ℕ) (F : K → K)
    (he : ∀ x ∈ rootsAt K (n+1), F (clock K f x)=clock K f (F x))
    (hm : ∀ x ∈ rootsAt K (n+1), F x ∈ rootsAt K n)
    (hp : ∀ y ∈ rootsAt K n, clock K f y=y)
    (ht : TwoFibers K (rootsAt K (n+1)) F) :
    ∀ x ∈ rootsAt K (n+1), clock K (2*f) x=x := by
  intro x hx
  let y := clock K f x
  let z := clock K f y
  have hy : y∈rootsAt K (n+1) := clock_preserves K _ _ hx
  have hz : z∈rootsAt K (n+1) := clock_preserves K _ _ hy
  have hFy : F y=F x := (he x hx).trans (hp _ (hm x hx))
  have hFz : F z=F y := (he y hy).trans (hp _ (hm y hy))
  have hzEq : z=x := by
    rcases ht x hx y hy z hz hFy.symm (hFz.trans hFy).symm with h|h|h
    · change clock K f y=x
      rw [← h]
      exact h.symm
    · exact h.symm
    · have hh : x=y := clock_injective K f h
      change clock K f y=x
      rw [← hh]
      exact hh.symm
  rw [two_mul,clock_add]
  exact hzEq

/-- Two independent divisibility conditions, not just the
one-clock obstruction to surjectivity. n+1 is the parent iteration. -/
theorem two_fiber_phase_clock (n f : ℕ) (hn : 2≤n)
    (F : K → K)
    (he : ∀ x ∈ rootsAt K (n+1), F (clock K f x)=clock K f (F x))
    (hm : ∀ x ∈ rootsAt K (n+1), F x ∈ rootsAt K n)
    (hs : ∀ y ∈ rootsAt K n, ∃ x ∈ rootsAt K (n+1), F x=y)
    (ht : TwoFibers K (rootsAt K (n+1)) F) :
    (n+1)∣f ∧ (n+2)∣(2*f) := by
  have hp := adjacent_parent_fixed K n f F he hs
  exact ⟨root_clock_order K n f hn hp,
    root_clock_order K (n+1) (2*f) (by omega)
      (child_clock_squared_fixed K n f F he hm hp ht)⟩

/-- Uniform arithmetic state is impossible across an arbitrarily long
consecutive hierarchy. A field's Frobenius exponent would be divisible
by each represented parent iteration. -/
theorem no_fixed_finite_phase_clock (f : ℕ) (hf : 0<f)
    (F : ℕ → K → K)
    (he : ∀ n≥2, ∀ x ∈ rootsAt K (n+1),
      F n (clock K f x)=clock K f (F n x))
    (hs : ∀ n≥2, ∀ y ∈ rootsAt K n, ∃ x ∈ rootsAt K (n+1), F n x=y) :
    False := by
  let n := f+2
  have hn : 2≤n := by dsimp [n]; omega
  have hd := root_clock_order K n f hn
    (adjacent_parent_fixed K n f (F n) (he n hn) (hs n hn))
  have hle := Nat.le_of_dvd hf hd
  dsimp [n] at hle
  omega

/-- Two jointly separating marked parent maps force BOTH clocks, not
merely the square of the child clock. This applies to the angular floor
assignment and its conjugate ceiling assignment. -/
theorem joint_phase_clock (n f : ℕ) (hn : 2≤n)
    (F H : K → K)
    (heF : ∀ x ∈ rootsAt K (n+1), F (clock K f x)=clock K f (F x))
    (heH : ∀ x ∈ rootsAt K (n+1), H (clock K f x)=clock K f (H x))
    (hmF : ∀ x ∈ rootsAt K (n+1), F x∈rootsAt K n)
    (hmH : ∀ x ∈ rootsAt K (n+1), H x∈rootsAt K n)
    (hs : ∀ y ∈ rootsAt K n, ∃ x ∈ rootsAt K (n+1), F x=y)
    (hjoint : ∀ x∈rootsAt K (n+1), ∀ y∈rootsAt K (n+1),
      F x=F y → H x=H y → x=y) :
    (n+1)∣f ∧ (n+2)∣f := by
  have hp := adjacent_parent_fixed K n f F heF hs
  refine ⟨root_clock_order K n f hn hp,root_clock_order K (n+1) f (by omega) ?_⟩
  intro x hx
  exact hjoint (clock K f x) (clock_preserves K _ _ hx) x hx
    ((heF x hx).trans (hp _ (hmF x hx)))
    ((heH x hx).trans (hp _ (hmH x hx)))

end Residue

section MarkedPair
variable {G : Type*} [AddGroup G]

def floorParent (x : G×Bool) : G := x.1

def ceilingParent (a : G) (x : G×Bool) : G :=
  if x.2 then x.1+a else x.1

theorem marked_pair_injective (a : G) (ha : a≠0) :
    Function.Injective (fun x : G×Bool => (floorParent x,ceilingParent a x)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have h1 : i=j := congrArg Prod.fst h
  subst j
  have h2 := congrArg Prod.snd h
  cases s <;> cases t
  · rfl
  · exfalso
    change i=i+a at h2
    exact ha (add_left_cancel (show i+a=i+0 by simpa using h2.symm))
  · exfalso
    change i+a=i at h2
    exact ha (add_left_cancel (show i+a=i+0 by simpa using h2))
  · rfl

theorem parity_from_marked_pair (a : G) (ha : a≠0) (x : G×Bool) :
    floorParent x=ceilingParent a x ↔ x.2=false := by
  obtain ⟨j,b⟩ := x
  cases b <;> simp [floorParent,ceilingParent,ha,eq_comm]

end MarkedPair

section Norm
variable (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]

/-- Roots of the actual monic critical polynomial at target 16
are algebraic integers over Z, in any number field. -/
theorem sample_root_integral (n : ℕ) (x : L)
    (hx : aeval x (sample 16 n)=0) : IsIntegral ℤ x :=
  ⟨sample 16 n,(sample_monic_degree 16 n).1,hx⟩

theorem conjugate_product_lower (x : L) (hi : IsIntegral ℤ x) (hx : x≠0) :
    1≤∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ := by
  have hN := Algebra.isIntegral_norm ℚ hi
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hN
  have hz0 : z≠0 := by
    intro h
    rw [h,map_zero] at hz
    exact (Algebra.norm_ne_zero_iff.mpr hx) hz.symm
  have hp := congrArg (fun v : ℂ => ‖v‖)
    (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [← hz,← IsScalarTower.algebraMap_apply, norm_prod] at hp
  have hz1 : (1:ℝ)≤‖(z:ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h : (1:ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz0)
    exact_mod_cast h
  exact hz1.trans_eq (by simpa using hp)

/-- Every nonzero integral edge has nonnegative logarithmic product
over all embeddings. This is the field norm, not a multiset assumption. -/
theorem conjugate_log_lower (x : L) (hi : IsIntegral ℤ x) (hx : x≠0) :
    0≤∑ σ : L →ₐ[ℚ] ℂ, Real.log ‖σ x‖ := by
  rw [← Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr ((_root_.map_ne_zero σ).mpr hx))]
  exact Real.log_nonneg (conjugate_product_lower L x hi hx)

theorem conjugate_square_energy (x : L) (hi : IsIntegral ℤ x) (hx : x≠0) :
    (Fintype.card (L →ₐ[ℚ] ℂ):ℝ)≤∑ σ : L →ₐ[ℚ] ℂ, ‖σ x‖^2 := by
  have h0 := conjugate_log_lower L x hi hx
  have hterm (σ : L →ₐ[ℚ] ℂ) :
      2*Real.log ‖σ x‖≤‖σ x‖^2-1 := by
    have hp : 0<‖σ x‖ := norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr hx)
    have h := Real.log_le_sub_one_of_pos (pow_pos hp 2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (L →ₐ[ℚ] ℂ)))
    (fun σ _ => hterm σ)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
  linarith

/-- The actual arithmetic conjugates of any collection of distinct
parent/child root differences have normalized mean energy at least one.
No assumption of Galois-invariant angular order is made. -/
theorem root_matching_conjugate_energy {ι : Type*} (I : Finset ι)
    (n : ℕ) (p q : ι → L)
    (hp : ∀ i∈I, aeval (p i) (sample 16 n)=0)
    (hq : ∀ i∈I, aeval (q i) (sample 16 (n+1))=0)
    (hne : ∀ i∈I, q i≠p i) :
    (I.card:ℝ)*(Fintype.card (L →ₐ[ℚ] ℂ):ℝ) ≤
      ∑ σ : L →ₐ[ℚ] ℂ, ∑ i∈I, ‖σ (q i)-σ (p i)‖^2 := by
  classical
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := I) (fun i hi =>
    conjugate_square_energy L (q i-p i)
      ((sample_root_integral L (n+1) (q i) (hq i hi)).sub
        (sample_root_integral L n (p i) (hp i hi)))
      (sub_ne_zero.mpr (hne i hi)))
  simpa only [map_sub,Finset.sum_const,nsmul_eq_mul] using h

/-- Jensen's log bound via the elementary tangent inequality for log.
All finite sums and the normalization are explicit. -/
theorem log_sum_le_card_log_mean {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (x : ι → ℝ) (hx : ∀ i∈I,0<x i) :
    (∑ i∈I, Real.log (x i)) ≤
      (I.card:ℝ)*Real.log ((∑ i∈I,x i)/(I.card:ℝ)) := by
  have hc : 0<(I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have hs : 0<∑ i∈I,x i := Finset.sum_pos hx hI
  let A := (∑ i∈I,x i)/(I.card:ℝ)
  have hA : 0<A := div_pos hs hc
  have ht (i : ι) (hi : i∈I) :
      Real.log (x i)-Real.log A≤x i/A-1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hA)
    rw [Real.log_div (hx i hi).ne' hA.ne'] at h
    exact h
  have hb := Finset.sum_le_sum (fun i hi => ht i hi)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div] at hb
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hb
  have he : (∑ i∈I,x i)/A=(I.card:ℝ) := by
    dsimp [A]
    field_simp [hs.ne',hc.ne']
  rw [he,sub_self] at hb
  exact sub_nonpos.mp hb

def meanEnergy {ι : Type*} (I : Finset ι) (z : ι → L)
    (σ : L →ₐ[ℚ] ℂ) : ℝ :=
  (∑ i∈I, ‖σ (z i)‖^2)/(I.card:ℝ)

theorem mean_energy_pos {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (z : ι → L) (hne : ∀ i∈I,z i≠0) (σ : L →ₐ[ℚ] ℂ) :
    0 < meanEnergy L I z σ := by
  unfold meanEnergy
  apply div_pos
  · exact Finset.sum_pos (fun i hi => pow_pos (norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr (hne i hi))) 2) hI
  · exact_mod_cast Finset.card_pos.mpr hI

/-- Stronger than a mean-square bound: the sum of logarithms of the
per-embedding mean energies is nonnegative. -/
theorem conjugate_mean_log_budget {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (z : ι → L)
    (hi : ∀ i∈I,IsIntegral ℤ (z i)) (hne : ∀ i∈I,z i≠0) :
    0≤∑ σ : L →ₐ[ℚ] ℂ, Real.log (meanEnergy L I z σ) := by
  classical
  have hc : 0<(I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have hrow (σ : L →ₐ[ℚ] ℂ) :
      (∑ i∈I, Real.log (‖σ (z i)‖^2))≤
        (I.card:ℝ)*Real.log (meanEnergy L I z σ) :=
    log_sum_le_card_log_mean I hI _ (fun i hi =>
      pow_pos (norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr (hne i hi))) 2)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (L →ₐ[ℚ] ℂ)))
    (fun σ _ => hrow σ)
  rw [← Finset.mul_sum] at hsum
  have hnon : 0≤∑ σ : L →ₐ[ℚ] ℂ, ∑ i∈I, Real.log (‖σ (z i)‖^2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro i h
    simp_rw [Real.log_pow]
    norm_num
    rw [← Finset.mul_sum]
    exact mul_nonneg (by norm_num) (conjugate_log_lower L (z i) (hi i h) (hne i h))
  exact nonneg_of_mul_nonneg_right (hnon.trans hsum) hc

/-- Explicit count of low-energy embeddings from the log budget. -/
theorem low_energy_embedding_count {α : Type*} [DecidableEq α]
    (T B : Finset α) (hBT : B⊆T) (a : α → ℝ)
    (η U : ℝ) (hη : 0<η) (hU : 0<U)
    (hp : ∀ i∈T,0<a i) (hu : ∀ i∈T,a i≤U)
    (hb : ∀ i∈B,a i≤η)
    (hlog : 0≤∑ i∈T,Real.log (a i)) :
    (B.card:ℝ)*(Real.log U-Real.log η)≤(T.card:ℝ)*Real.log U := by
  have h1 : (∑ i∈B,Real.log (a i))≤(B.card:ℝ)*Real.log η := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := B) (fun i hi =>
        Real.log_le_log (hp i (hBT hi)) (hb i hi))
  have h2 : (∑ i∈T\B,Real.log (a i))≤((T\B).card:ℝ)*Real.log U := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := T\B) (fun i hi =>
        Real.log_le_log (hp i (Finset.mem_sdiff.mp hi).1) (hu i (Finset.mem_sdiff.mp hi).1))
  have hc : ((T\B).card:ℝ)=(T.card:ℝ)-(B.card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hBT,Nat.cast_sub (Finset.card_le_card hBT)]
  rw [hc,Finset.sum_sdiff_eq_sub hBT] at h2
  nlinarith only [h1,h2,hlog]
end Norm
end
end NecklacePhaseField
