import QuadraticExteriorDigitLaw
import Mathlib

/-!
# Formal Gauss obstruction for the rational exterior germ

Work at a positive rational radius, with the actual stabilized coefficient
series. A least maximizing coefficient makes multiplication exact; the
unbounded peaks exclude every finite nonzero polynomial relation over Q[t].
The analytic identification with the complex uniformizing germ is separate.
-/

namespace QuadraticExteriorGauss

open QuadraticExteriorArithmetic QuadraticExteriorDigitLaw
open PowerSeries Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev QSeries := PowerSeries ℚ

def exterior : QSeries := PowerSeries.mk limitCoeff

def W (r : ℚ) (f : QSeries) (k : ℕ) : ℚ :=
  padicNorm 2 (coeff k f) * r^k

def Bounded (r : ℚ) (f : QSeries) (B : ℚ) : Prop :=
  ∀ k, W r f k ≤ B

/-- The least coefficient index attaining a global upper bound. -/
def Peak (r : ℚ) (f : QSeries) (B : ℚ) (i : ℕ) : Prop :=
  Bounded r f B ∧ W r f i = B ∧ ∀ k < i, W r f k < B

theorem W_nonneg (r : ℚ) (hr : 0 ≤ r) (f : QSeries) (k : ℕ) :
    0 ≤ W r f k := mul_nonneg (padicNorm.nonneg _) (pow_nonneg hr _)

theorem W_neg (r : ℚ) (f : QSeries) (k : ℕ) : W r (-f) k = W r f k := by
  simp [W]

theorem peak_of_attained (r : ℚ) (f : QSeries) (B : ℚ)
    (hb : Bounded r f B) (he : ∃ i, W r f i = B) :
    ∃ i, Peak r f B i := by
  classical
  refine ⟨Nat.find he, hb, Nat.find_spec he, ?_⟩
  intro k hk
  exact lt_of_le_of_ne (hb k)
    (fun h => (not_lt_of_ge (Nat.find_min' he h)) hk)

theorem weighted_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℚ)
    (r : ℚ) (hr : 0 < r) (k : ℕ) (B : ℚ) (hB : 0 ≤ B)
    (h : ∀ j ∈ s, padicNorm 2 (z j) * r^k ≤ B) :
    padicNorm 2 (∑ j ∈ s, z j) * r^k ≤ B := by
  have hp := pow_pos hr k
  apply (le_div_iff₀ hp).mp
  apply padicNorm.sum_le'
  · intro j hj
    exact (le_div_iff₀ hp).mpr (h j hj)
  · exact div_nonneg hB hp.le

theorem weighted_sum_lt {ι : Type*} (s : Finset ι) (z : ι → ℚ)
    (r : ℚ) (hr : 0 < r) (k : ℕ) (B : ℚ) (hB : 0 < B)
    (h : ∀ j ∈ s, padicNorm 2 (z j) * r^k < B) :
    padicNorm 2 (∑ j ∈ s, z j) * r^k < B := by
  have hp := pow_pos hr k
  apply (lt_div_iff₀ hp).mp
  apply padicNorm.sum_lt'
  · intro j hj
    exact (lt_div_iff₀ hp).mpr (h j hj)
  · exact div_pos hB hp

theorem weighted_pair (r : ℚ) (f g : QSeries) (i j k : ℕ) (h : i+j=k) :
    padicNorm 2 (coeff i f * coeff j g) * r^k =
      W r f i * W r g j := by
  rw [padicNorm.mul, ← h, pow_add]
  unfold W
  ring

theorem bound_mul (r : ℚ) (hr : 0 < r) (f g : QSeries) (B C : ℚ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : Bounded r f B) (hg : Bounded r g C) :
    Bounded r (f*g) (B*C) := by
  intro k
  unfold W
  rw [PowerSeries.coeff_mul]
  apply weighted_sum_le _ _ r hr k (B*C) (mul_nonneg hB hC)
  rintro ⟨i,j⟩ hij
  have hs : i+j=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [weighted_pair r f g i j k hs]
  exact mul_le_mul (hf i) (hg j) (W_nonneg r hr.le g j) hB

theorem pair_strict (r : ℚ) (hr : 0 < r) (f g : QSeries) (B C : ℚ)
    (hB : 0 < B) (hC : 0 < C) (i j : ℕ)
    (hf : Peak r f B i) (hg : Peak r g C j)
    (a b : ℕ) (h : a < i ∨ b < j) :
    W r f a * W r g b < B*C := by
  rcases h with ha | hb
  · calc
      _ ≤ W r f a * C := mul_le_mul_of_nonneg_left (hg.1 b) (W_nonneg r hr.le f a)
      _ < _ := mul_lt_mul_of_pos_right (hf.2.2 a ha) hC
  · calc
      _ ≤ B * W r g b := mul_le_mul_of_nonneg_right (hf.1 a) (W_nonneg r hr.le g b)
      _ < _ := mul_lt_mul_of_pos_left (hg.2.2 b hb) hB

/-- Multiplication of least weighted peaks is exact; no cancellation is
possible at their summed index. -/
theorem peak_mul (r : ℚ) (hr : 0 < r) (f g : QSeries) (B C : ℚ)
    (hB : 0 < B) (hC : 0 < C) (i j : ℕ)
    (hf : Peak r f B i) (hg : Peak r g C j) :
    Peak r (f*g) (B*C) (i+j) := by
  refine ⟨bound_mul r hr f g B C hB.le hC.le hf.1 hg.1, ?_, ?_⟩
  · unfold W
    rw [PowerSeries.coeff_mul]
    let s := Finset.HasAntidiagonal.antidiagonal (i+j)
    let z : ℕ×ℕ → ℚ := fun p => coeff p.1 f * coeff p.2 g
    have hm : (i,j) ∈ s := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have hdom : ∀ p ∈ s, p ≠ (i,j) →
        padicNorm 2 (z p) < padicNorm 2 (z (i,j)) := by
      rintro ⟨a,b⟩ hp hne
      have hs : a+b=i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hne' : a ≠ i ∨ b ≠ j := by
        by_contra h
        push_neg at h
        exact hne (Prod.ext h.1 h.2)
      have hlt : a < i ∨ b < j := by omega
      have hw : padicNorm 2 (coeff a f*coeff b g)*r^(i+j) <
          padicNorm 2 (coeff i f*coeff j g)*r^(i+j) := by
        rw [weighted_pair r f g a b (i+j) hs, weighted_pair r f g i j (i+j) rfl,
          hf.2.1,hg.2.1]
        exact pair_strict r hr f g B C hB hC i j hf hg a b hlt
      change padicNorm 2 (coeff a f*coeff b g) <
        padicNorm 2 (coeff i f*coeff j g)
      by_contra! hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn (pow_pos hr (i+j)).le)) hw
    change padicNorm 2 (∑ p ∈ s,z p)*r^(i+j) = B*C
    rw [IsNonarchimedean.apply_sum_eq_of_lt
      (f := padicNorm 2) (fun _ _ => padicNorm.nonarchimedean)
      (fun a => (padicNorm.neg a).symm) hm hdom]
    change padicNorm 2 (coeff i f*coeff j g)*r^(i+j) = B*C
    rw [weighted_pair r f g i j (i+j) rfl,hf.2.1,hg.2.1]
  · intro k hk
    unfold W
    rw [PowerSeries.coeff_mul]
    apply weighted_sum_lt _ _ r hr k (B*C) (mul_pos hB hC)
    rintro ⟨a,b⟩ hp
    have hs : a+b=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [weighted_pair r f g a b k hs]
    exact pair_strict r hr f g B C hB hC i j hf hg a b (by omega)

theorem peak_one (r : ℚ) : Peak r (1:QSeries) 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    by_cases hk : k=0
    · subst k
      simp [W]
    · simp [W,PowerSeries.coeff_one,hk]
  · simp [W]
  · intro k hk
    omega

theorem peak_pow (r : ℚ) (hr : 0 < r) (f : QSeries) (B : ℚ) (hB : 0 < B)
    (i : ℕ) (hf : Peak r f B i) (n : ℕ) :
    ∃ j, Peak r (f^n) (B^n) j := by
  induction n with
  | zero => exact ⟨0,by simpa using peak_one r⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+i,?_⟩
    rw [pow_succ,pow_succ]
    exact peak_mul r hr (f^n) f (B^n) B (pow_pos hB _) hB j i hj hf

theorem limitCoeff_zero : limitCoeff 0 = 0 := by
  rw [limitCoeff_eq 0 0 (by decide),normCoeff,jet_coeff_zero]
  simp

theorem exterior_bound_linear (r : ℚ) (hr : 0 ≤ r) (k : ℕ) :
    W r exterior k ≤ ((k:ℚ)+1)*r^k := by
  unfold W exterior
  rw [PowerSeries.coeff_mk]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  by_cases hk : k=0
  · subst k
    simp [limitCoeff_zero]
  · exact limitCoeff_norm_linear k (Nat.pos_of_ne_zero hk)

theorem exterior_W_peak (r : ℚ) (n : ℕ) :
    W r exterior (gap n) = (2:ℚ)^(n+1)*r^(gap n) := by
  simp [W,exterior,limitCoeff_norm_peak]

/-- Each radius strictly inside the unit disk has an attained finite peak. -/
theorem exterior_hasPeak (r : ℚ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ B i, 0 < B ∧ Peak r exterior B i := by
  have h1 : 0 < W r exterior 1 := by
    have h := exterior_W_peak r 0
    change W r exterior 1 = (2:ℚ)^1*r^1 at h
    rw [h]
    positivity
  have hrR : 0 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hrR1 : (r:ℝ) < 1 := by exact_mod_cast hr1
  have hlim : Tendsto (fun k : ℕ => ((k:ℝ)+1)*(r:ℝ)^k) atTop (𝓝 0) := by
    simpa only [add_mul,one_mul,add_zero] using
      (tendsto_self_mul_const_pow_of_lt_one hrR hrR1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hrR hrR1)
  have ht : ∀ᶠ k : ℕ in atTop, ((k:ℝ)+1)*(r:ℝ)^k < (W r exterior 1:ℝ) :=
    hlim.eventually (Iio_mem_nhds (by exact_mod_cast h1))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ht
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range (N+2))
    (W r exterior) (by simp)
  have hb1 := hmax 1 (Finset.mem_range.mpr (by omega))
  have hb : Bounded r exterior (W r exterior i) := by
    intro k
    by_cases hk : k < N+2
    · exact hmax k (Finset.mem_range.mpr hk)
    · have hlt : ((k:ℚ)+1)*r^k < W r exterior 1 := by
        exact_mod_cast hN k (by omega)
      exact (exterior_bound_linear r hr.le k).trans (hlt.le.trans hb1)
  obtain ⟨j,hj⟩ := peak_of_attained r exterior _ hb ⟨i,rfl⟩
  exact ⟨_,j,h1.trans_le hb1,hj⟩

/-- Large peaks at explicit rational radii, using Bernoulli's inequality. -/
theorem exterior_peak_unbounded (T : ℚ) :
    ∃ r B i, (1/2:ℚ) ≤ r ∧ r < 1 ∧ T < B ∧ 0 < B ∧ Peak r exterior B i := by
  obtain ⟨n,hn⟩ := exists_nat_gt T
  let m := n+1
  have hpow : T < (2:ℚ)^m := by
    have h1 := index_lt_gap n
    have h2 := gap_add_one n
    have h3 : n < (2:ℕ)^(n+1) := by omega
    exact hn.trans (by exact_mod_cast h3)
  let D : ℚ := (gap m:ℚ)+1
  have hD : 1 ≤ D := by
    have h0 : 0 ≤ (gap m:ℚ) := by positivity
    dsimp [D]
    linarith
  let δ : ℚ := 1/(2*D)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
    linarith
  let r : ℚ := 1-δ
  have hr : 0 < r := by dsimp [r]; linarith
  have hr0 : (1/2:ℚ) ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hmul : (gap m:ℚ)*δ ≤ 1/2 := by
    dsimp [δ]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
    dsimp [D]
    ring_nf
    linarith
  have hp : (1/2:ℚ) ≤ r^(gap m) := by
    calc
      _ ≤ 1+(gap m:ℚ)*(r-1) := by dsimp [r]; linarith
      _ ≤ _ := one_add_mul_sub_le_pow (by linarith : (-1:ℚ) ≤ r) _
  obtain ⟨B,i,hB,hi⟩ := exterior_hasPeak r hr hr1
  have hb := hi.1 (gap m)
  rw [exterior_W_peak] at hb
  have hh : (2:ℚ)^m ≤ B := by
    calc
      _ = (2:ℚ)^(m+1)*(1/2) := by rw [pow_succ]; ring
      _ ≤ (2:ℚ)^(m+1)*r^(gap m) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ B := hb
  exact ⟨r,B,i,hr0,hr1,hpow.trans_le hh,hB,hi⟩

/-- Polynomial coefficients have a common finite upper bound independent of
the radius r ≤ 1. -/
def polyBudget (p : Polynomial ℚ) : ℚ :=
  ∑ k ∈ Finset.range (p.natDegree+1), padicNorm 2 (p.coeff k)

theorem polyBudget_nonneg (p : Polynomial ℚ) : 0 ≤ polyBudget p :=
  Finset.sum_nonneg (fun _ _ => padicNorm.nonneg _)

theorem poly_bound (r : ℚ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (p : Polynomial ℚ) :
    Bounded r (p:QSeries) (polyBudget p) := by
  intro k
  unfold W
  rw [Polynomial.coeff_coe]
  by_cases hk : k ≤ p.natDegree
  · calc
      _ ≤ padicNorm 2 (p.coeff k) :=
        mul_le_of_le_one_right (padicNorm.nonneg _) (pow_le_one₀ hr hr1)
      _ ≤ _ := Finset.single_le_sum
        (s:=Finset.range (p.natDegree+1)) (f:=fun j => padicNorm 2 (p.coeff j))
        (fun _ _ => padicNorm.nonneg _) (Finset.mem_range.mpr (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),padicNorm.zero,zero_mul]
    exact polyBudget_nonneg p

theorem poly_hasPeak (r : ℚ) (hr : 0 ≤ r) (p : Polynomial ℚ) :
    ∃ B i, Peak r (p:QSeries) B i := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range (p.natDegree+1))
    (W r (p:QSeries)) (by simp)
  have hb : Bounded r (p:QSeries) (W r (p:QSeries) i) := by
    intro k
    by_cases hk : k ≤ p.natDegree
    · exact hmax k (Finset.mem_range.mpr (by omega))
    · unfold W
      rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        padicNorm.zero,zero_mul]
      exact W_nonneg r hr _ _
  obtain ⟨j,hj⟩ := peak_of_attained r _ _ hb ⟨i,rfl⟩
  exact ⟨_,j,hj⟩

theorem bound_sum {ι : Type*} (s : Finset ι) (f : ι → QSeries)
    (r : ℚ) (hr : 0 < r) (B : ℚ) (hB : 0 ≤ B)
    (h : ∀ j ∈ s, Bounded r (f j) B) :
    Bounded r (∑ j ∈ s,f j) B := by
  intro k
  unfold W
  rw [map_sum]
  exact weighted_sum_le s (fun j => coeff k (f j)) r hr k B hB
    (fun j hj => h j hj k)

/-- No nonzero polynomial in the stabilized rational series with polynomial
coefficients can vanish. This is the formal Q(t)-algebraicity obstruction. -/
theorem no_polynomial_relation (b : ℕ → Polynomial ℚ) (N : ℕ)
    (hb : b (N+1) ≠ 0) :
    (∑ j ∈ Finset.range (N+2), (b j:QSeries)*exterior^j) ≠ 0 := by
  classical
  let p := b (N+1)
  let k := p.natDegree
  have hcoeff : p.coeff k ≠ 0 := by
    change p.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hb
  let C : ℚ := padicNorm 2 (p.coeff k)*(1/2:ℚ)^k
  have hC : 0 < C := by
    exact mul_pos (lt_of_le_of_ne (padicNorm.nonneg _)
      (Ne.symm (padicNorm.nonzero hcoeff))) (by positivity)
  let B : ℚ := 1 + ∑ j ∈ Finset.range (N+2), polyBudget (b j)
  have hB : 0 < B := by
    dsimp [B]
    have h := Finset.sum_nonneg
      (s:=Finset.range (N+2)) (f:=fun j => polyBudget (b j))
      (fun _ _ => polyBudget_nonneg _)
    linarith
  have hBj : ∀ j < N+2, polyBudget (b j) ≤ B := by
    intro j hj
    have h := Finset.single_le_sum
      (s:=Finset.range (N+2)) (f:=fun j => polyBudget (b j))
      (fun _ _ => polyBudget_nonneg _) (Finset.mem_range.mpr hj)
    dsimp [B]
    linarith
  obtain ⟨r,A,i,hr0,hr1,hA,hApos,hi⟩ :=
    exterior_peak_unbounded (max 1 (B/C))
  have hr : 0 < r := by linarith
  have hA1 : 1 < A := (le_max_left _ _).trans_lt hA
  have hBA : B < C*A := by
    have hh := (le_max_right 1 (B/C)).trans_lt hA
    have h := (div_lt_iff₀ hC).mp hh
    simpa [mul_comm] using h
  obtain ⟨D,l,hl⟩ := poly_hasPeak r hr.le p
  have hCD : C ≤ D := by
    calc
      _ ≤ W r (p:QSeries) k := by
        unfold W C
        rw [Polynomial.coeff_coe]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr0 _)
          (padicNorm.nonneg _)
      _ ≤ D := hl.1 k
  have hD : 0 < D := hC.trans_le hCD
  obtain ⟨u,hu⟩ := peak_pow r hr exterior A hApos i hi (N+1)
  have htop := peak_mul r hr (p:QSeries) (exterior^(N+1)) D (A^(N+1))
    hD (pow_pos hApos _) l u hl hu
  have hlow : Bounded r (∑ j ∈ Finset.range (N+1),
      (b j:QSeries)*exterior^j) (B*A^N) := by
    apply bound_sum _ _ r hr _ (mul_nonneg hB.le (pow_nonneg hApos.le _))
    intro j hj
    obtain ⟨v,hv⟩ := peak_pow r hr exterior A hApos i hi j
    have hbj : Bounded r (b j:QSeries) B := by
      intro x
      exact (poly_bound r hr.le hr1.le (b j) x).trans
        (hBj j (by have := Finset.mem_range.mp hj; omega))
    have hh := bound_mul r hr (b j:QSeries) (exterior^j) B (A^j)
      hB.le (pow_nonneg hApos.le _) hbj hv.1
    intro x
    exact (hh x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hA1.le (by have := Finset.mem_range.mp hj; omega)) hB.le)
  have hstrict : B*A^N < D*A^(N+1) := by
    calc
      _ < (C*A)*A^N := mul_lt_mul_of_pos_right hBA (pow_pos hApos _)
      _ ≤ (D*A)*A^N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCD hApos.le) (pow_nonneg hApos.le _)
      _ = _ := by rw [pow_succ]; ring
  intro hz
  rw [Finset.sum_range_succ] at hz
  have he : (p:QSeries)*exterior^(N+1) =
      -(∑ j ∈ Finset.range (N+1),(b j:QSeries)*exterior^j) := by
    change (b (N+1):QSeries)*exterior^(N+1) = _
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  have h := htop.2.1
  rw [he,W_neg] at h
  have hh := hlow (l+u)
  rw [h] at hh
  exact (not_le_of_gt hstrict) hh

end
end QuadraticExteriorGauss
