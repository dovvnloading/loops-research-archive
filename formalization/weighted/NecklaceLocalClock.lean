import Mathlib

/-!
# Exact ultrametric return clock

The block map below is the actual quadratic iterate over an ultrametric
normed field with norm(2)=1/2. The intermediate unit conditions describe a
primitive residue return to zero. No complex uniformization is used.
-/
namespace NecklaceLocalClock

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
noncomputable section

theorem norm_sub_max (x y : K) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_add_dominant (x y : K) (h : ‖y‖<‖x‖) : ‖x+y‖=‖x‖ := by
  have hu := IsUltrametricDist.norm_add_le_max x y
  rw [max_eq_left h.le] at hu
  apply le_antisymm hu
  have hv := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right,norm_neg] at hv
  by_contra! hb
  exact (not_lt_of_ge hv) (max_lt hb h)

def quad (c : K) : ℕ → K → K
  | 0,z => z
  | n+1,z => (quad c n z)^2+c

theorem quad_add (c z : K) (m n : ℕ) :
    quad c (m+n) z=quad c n (quad c m z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change quad c (m+n) z^2+c=quad c n (quad c m z)^2+c
    rw [ih]

theorem quad_diff (c z w : K) (n : ℕ) :
    quad c (n+1) z-quad c (n+1) w =
      (quad c n z-quad c n w)*(quad c n z+quad c n w) := by
  simp only [quad]
  ring

theorem quad_unit_bound (c z : K) (hc : ‖c‖≤1) (hz : ‖z‖≤1) (n : ℕ) :
    ‖quad c n z‖≤1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    change ‖quad c n z ^ 2+c‖≤1
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_pow]
    exact max_le (pow_le_one₀ (norm_nonneg _) ih) hc

theorem quad_difference_small (c z w : K) (hc : ‖c‖≤1)
    (hz : ‖z‖≤1/2) (hw : ‖w‖≤1/2) (j : ℕ) :
    ‖quad c (j+1) z-quad c (j+1) w‖≤1/4 := by
  induction j with
  | zero =>
    rw [quad_diff,norm_mul]
    change ‖z-w‖*‖z+w‖≤1/4
    have h1 := (norm_sub_max z w).trans (max_le hz hw)
    have h2 := (IsUltrametricDist.norm_add_le_max z w).trans (max_le hz hw)
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  | succ j ih =>
    rw [quad_diff,norm_mul]
    have h1 := quad_unit_bound c z hc (hz.trans (by norm_num)) (j+1)
    have h2 := quad_unit_bound c w hc (hw.trans (by norm_num)) (j+1)
    have hs := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    simpa using mul_le_mul ih hs (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)

/-- At a nonzero residue phase both lifted iterates are units. Their
sum has norm exactly 1/2, since their difference already has norm ≤1/4. -/
theorem intermediate_sum_norm (c z w : K) (hc : ‖c‖≤1)
    (h2 : ‖(2:K)‖=1/2) (hz : ‖z‖≤1/2) (hw : ‖w‖≤1/2)
    (j : ℕ) (hunit : ‖quad c (j+1) 0‖=1) :
    ‖quad c (j+1) z+quad c (j+1) w‖=1/2 := by
  have h0 := quad_difference_small c w 0 hc hw (by simp) j
  have hw1 : ‖quad c (j+1) w‖=1 := by
    have he : quad c (j+1) w =
        quad c (j+1) 0+(quad c (j+1) w-quad c (j+1) 0) := by ring
    rw [he,norm_add_dominant _ _ (by rw [hunit]; linarith),hunit]
  have hd := quad_difference_small c z w hc hz hw j
  have ht : ‖(2:K)*quad c (j+1) w‖=1/2 := by rw [norm_mul,h2,hw1,mul_one]
  have he : quad c (j+1) z+quad c (j+1) w =
      (2:K)*quad c (j+1) w+(quad c (j+1) z-quad c (j+1) w) := by ring
  rw [he,norm_add_dominant _ _ (by rw [ht]; linarith),ht]

/-- Exact return-block secant law. The block has length t+1. -/
theorem quadratic_block_norm (c z w : K) (hc : ‖c‖≤1)
    (h2 : ‖(2:K)‖=1/2) (hz : ‖z‖≤1/2) (hw : ‖w‖≤1/2)
    (t : ℕ) (hunit : ∀ j<t, ‖quad c (j+1) 0‖=1) :
    ‖quad c (t+1) z-quad c (t+1) w‖ =
      ‖z-w‖*‖z+w‖*(1/2:ℝ)^t := by
  induction t with
  | zero => rw [quad_diff,norm_mul]; simp [quad]
  | succ t ih =>
    rw [quad_diff,norm_mul,ih (fun j hj => hunit j (by omega)),
      intermediate_sum_norm c z w hc h2 hz hw t (hunit t (by omega)),pow_succ]
    ring

def returnSeq (F : K → K) : ℕ → K
  | 0 => 0
  | k+1 => F (returnSeq F k)

theorem return_seq_actual (c : K) (t k : ℕ) :
    returnSeq (quad c (t+1)) k=quad c ((t+1)*k) 0 := by
  induction k with
  | zero => simp [returnSeq,quad]
  | succ k ih =>
    change quad c (t+1) (returnSeq (quad c (t+1)) k)=_
    rw [ih,Nat.mul_succ]
    exact (quad_add c 0 ((t+1)*k) (t+1)).symm

def BlockLaw (F : K → K) (t : ℕ) : Prop :=
  ∀ z w : K, ‖z‖≤1/2 → ‖w‖≤1/2 →
    ‖F z-F w‖=‖z-w‖*‖z+w‖*(1/2:ℝ)^t

theorem actual_block_law (c : K) (t : ℕ) (hc : ‖c‖≤1)
    (h2 : ‖(2:K)‖=1/2) (hunit : ∀ j<t, ‖quad c (j+1) 0‖=1) :
    BlockLaw (quad c (t+1)) t :=
  fun z w hz hw => quadratic_block_norm c z w hc h2 hz hw t hunit

/-- All positive return norms coincide with the first; the displacement
between consecutive returns is at most the squared first-return norm. -/
theorem return_norm_stable (F : K → K) (t : ℕ) (hF : BlockLaw F t)
    (hq0 : 0<‖F 0‖) (hq : ‖F 0‖≤1/2) (k : ℕ) :
    ‖returnSeq F (k+1)‖=‖F 0‖ ∧
      ‖returnSeq F (k+2)-returnSeq F (k+1)‖≤‖F 0‖^2 := by
  have hr : (1/2:ℝ)^t≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  induction k with
  | zero =>
    change ‖F 0‖=‖F 0‖ ∧ ‖F (F 0)-F 0‖≤‖F 0‖^2
    refine ⟨rfl,?_⟩
    rw [hF (F 0) 0 hq (by simp),sub_zero,add_zero,← pow_two]
    simpa using mul_le_mul_of_nonneg_left hr (sq_nonneg ‖F 0‖)
  | succ k ih =>
    let u := returnSeq F (k+1)
    let v := returnSeq F (k+2)
    have hu : ‖u‖=‖F 0‖ := ih.1
    have hd : ‖v-u‖≤‖F 0‖^2 := ih.2
    have hlt : ‖v-u‖<‖u‖ := by
      rw [hu]
      nlinarith [mul_le_mul_of_nonneg_left hq hq0.le]
    have hv : ‖v‖=‖F 0‖ := by
      have he : v=u+(v-u) := by ring
      rw [he,norm_add_dominant _ _ hlt,hu]
    have hs : ‖v+u‖≤1 := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hv.le.trans (hq.trans (by norm_num))) (hu.le.trans (hq.trans (by norm_num))))
    change ‖v‖=‖F 0‖ ∧ ‖F v-F u‖≤‖F 0‖^2
    refine ⟨hv,?_⟩
    rw [hF v u (hv.le.trans hq) (hu.le.trans hq)]
    calc
      _ ≤ (‖F 0‖^2*1)*1 :=
        mul_le_mul (mul_le_mul hd hs (norm_nonneg _) (sq_nonneg _))
          hr (by positivity) (by positivity)
      _ = _ := by ring

theorem first_norm_from_late_return (F : K → K) (t k : ℕ)
    (hF : BlockLaw F t) (hq : ‖F 0‖≤1/2)
    (hret : 0<‖returnSeq F (k+1)‖) :
    ‖F 0‖=‖returnSeq F (k+1)‖ := by
  have hp : 0<‖F 0‖ := by
    by_contra! hbad
    have hz : F 0=0 := norm_eq_zero.mp (le_antisymm hbad (norm_nonneg _))
    have he (j : ℕ) : returnSeq F j=0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [returnSeq,ih,hz]
    rw [he,norm_zero] at hret
    exact (lt_irrefl _ hret)
  exact (return_norm_stable F t hF hp hq k).1.symm

/-- Exact successive-return difference norm. The factor q/2 at each
subsequent block is forced by the sum of two close, nonzero returns. -/
theorem return_delta_exact (F : K → K) (t : ℕ) (hF : BlockLaw F t)
    (h2 : ‖(2:K)‖=1/2) (hq0 : 0<‖F 0‖) (hq : ‖F 0‖≤1/4) (k : ℕ) :
    ‖returnSeq F (k+2)-returnSeq F (k+1)‖ =
      ‖F 0‖^2*(1/2:ℝ)^t*(‖F 0‖/2*(1/2:ℝ)^t)^k := by
  have hq' : ‖F 0‖≤1/2 := hq.trans (by norm_num)
  induction k with
  | zero =>
    change ‖F (F 0)-F 0‖=_
    rw [hF (F 0) 0 hq' (by simp),sub_zero,add_zero,← pow_two,pow_zero,mul_one]
  | succ k ih =>
    let u := returnSeq F (k+1)
    let v := returnSeq F (k+2)
    have hu : ‖u‖=‖F 0‖ := (return_norm_stable F t hF hq0 hq' k).1
    have hv : ‖v‖=‖F 0‖ := (return_norm_stable F t hF hq0 hq' (k+1)).1
    have hd : ‖v-u‖≤‖F 0‖^2 := (return_norm_stable F t hF hq0 hq' k).2
    have htwo : ‖(2:K)*u‖=‖F 0‖/2 := by rw [norm_mul,h2,hu]; ring
    have hlt : ‖v-u‖<‖(2:K)*u‖ := by
      rw [htwo]
      nlinarith [mul_le_mul_of_nonneg_left hq hq0.le]
    have hs : ‖v+u‖=‖F 0‖/2 := by
      have he : v+u=(2:K)*u+(v-u) := by ring
      rw [he,norm_add_dominant _ _ hlt,htwo]
    change ‖F v-F u‖=_
    rw [hF v u (hv.le.trans hq') (hu.le.trans hq'),hs,
      show ‖v-u‖=‖F 0‖^2*(1/2:ℝ)^t*(‖F 0‖/2*(1/2:ℝ)^t)^k from ih,pow_succ]
    ring

/-- A sum of consecutive differences with strictly decreasing norms
has exactly the norm of its first term. -/
theorem decreasing_differences (u : ℕ → K)
    (hd : ∀ a b : ℕ, a<b → ‖u (b+1)-u b‖<‖u (a+1)-u a‖)
    (a k : ℕ) :
    ‖u (a+1+k)-u a‖=‖u (a+1)-u a‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := hd a (a+1+k) (by omega)
    rw [← ih] at hlt
    have he : u (a+1+(k+1))-u a =
      (u (a+1+k)-u a)+(u (a+1+k+1)-u (a+1+k)) := by
      rw [show a+1+(k+1)=a+1+k+1 by omega]
      ring
    rw [he,norm_add_dominant _ _ hlt,ih]


/-- The small parameter disk is mapped into itself by every critical
polynomial. -/
theorem small_parameter_orbit (c : K) (hc : ‖c‖≤1/2) (n : ℕ) :
    ‖quad c n 0‖≤1/2 := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    change ‖quad c n 0 ^ 2+c‖≤1/2
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_pow]
    exact max_le ((pow_le_pow_left₀ (norm_nonneg _) ih 2).trans (by norm_num)) hc

/-- Every positive critical polynomial is an exact isometry on the
even parameter disk. The linear parameter difference strictly dominates
the quadratic correction at every step. -/
theorem even_parameter_isometry (c d : K) (hc : ‖c‖≤1/2) (hd : ‖d‖≤1/2)
    (n : ℕ) :
    ‖quad c (n+1) 0-quad d (n+1) 0‖=‖c-d‖ := by
  by_cases he : c=d
  · subst d; simp
  have hpos : 0<‖c-d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    have hsum : ‖quad c (n+1) 0+quad d (n+1) 0‖≤1/2 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (small_parameter_orbit c hc _) (small_parameter_orbit d hd _))
    have hprod : ‖(quad c (n+1) 0-quad d (n+1) 0)*
        (quad c (n+1) 0+quad d (n+1) 0)‖<‖c-d‖ := by
      rw [norm_mul,ih]
      exact mul_lt_of_lt_one_right hpos (hsum.trans_lt (by norm_num))
    have hdiff : quad c (n+1+1) 0-quad d (n+1+1) 0 =
        (c-d)+(quad c (n+1) 0-quad d (n+1) 0)*
          (quad c (n+1) 0+quad d (n+1) 0) := by
      simp only [quad]
      ring
    rw [hdiff,norm_add_dominant _ _ hprod]

theorem chebyshev_fixed_return (n : ℕ) : quad (-2:K) (n+2) 0=2 := by
  induction n with
  | zero => norm_num [quad]
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,quad,ih]
    norm_num

/-- At the exceptional escape target of valuation one, the distance
to the Chebyshev parameter is measured exactly by R-2. -/
theorem chebyshev_target_distance (c R : K) (hc : ‖c‖≤1/2)
    (h2 : ‖(2:K)‖=1/2) (n : ℕ) (hR : quad c (n+2) 0=R) :
    ‖c+2‖=‖R-2‖ := by
  have hm : ‖(-2:K)‖≤1/2 := by simpa [norm_neg,h2]
  have he := even_parameter_isometry c (-2) hc hm (n+1)
  rw [hR,chebyshev_fixed_return,sub_neg_eq_add] at he
  exact he.symm


end
end NecklaceLocalClock
