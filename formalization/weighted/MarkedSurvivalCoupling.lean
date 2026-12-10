import Mathlib

/-!
# Matched survival coupling

A finite, two-carrier certificate for marked observable contraction.
The two fine occurrence types may be unrelated; the match is a
nonnegative subtransport, not a quotient or an identification.
No physical realization of the certificate is asserted here.
-/

open scoped BigOperators

namespace MarkedSurvivalCoupling

variable {I J : Type*} [Fintype I] [Fintype J]

def rowMass (w : I → J → ℝ) (i : I) : ℝ := ∑ j, w i j
def colMass (w : I → J → ℝ) (j : J) : ℝ := ∑ i, w i j
def mass (w : I → J → ℝ) : ℝ := ∑ i, ∑ j, w i j
def expectation (p u : I → ℝ) : ℝ := ∑ i, p i * u i
def survival (p h : I → ℝ) : ℝ := ∑ i, p i * h i
noncomputable def tilt (p h : I → ℝ) (a : ℝ) (i : I) : ℝ := p i * h i / a

noncomputable def matchedTilt (w : I → J → ℝ) (h : I → ℝ) (k : J → ℝ)
    (a b : ℝ) (i : I) (j : J) : ℝ :=
  w i j * min (h i / a) (k j / b)

def rewardMass (w reward : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * reward i j

theorem tilt_total (p h : I → ℝ) (ha : 0 < survival p h) :
    (∑ i, tilt p h (survival p h) i) = 1 := by
  calc
    _ = survival p h * (survival p h)⁻¹ := by
      simp only [tilt, survival, div_eq_mul_inv, Finset.sum_mul]
    _ = 1 := mul_inv_cancel₀ (ne_of_gt ha)

theorem matchedTilt_nonneg (w : I → J → ℝ) (h : I → ℝ) (k : J → ℝ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i j, 0 ≤ w i j) (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (i : I) (j : J) : 0 ≤ matchedTilt w h k a b i j := by
  exact mul_nonneg (hw i j)
    (le_min (div_nonneg (hh i) ha.le) (div_nonneg (hk j) hb.le))

theorem matchedTilt_row_le (w : I → J → ℝ) (p h : I → ℝ) (k : J → ℝ)
    (a b : ℝ) (ha : 0 < a) (hw : ∀ i j, 0 ≤ w i j)
    (hh : ∀ i, 0 ≤ h i) (hr : ∀ i, rowMass w i ≤ p i) (i : I) :
    rowMass (matchedTilt w h k a b) i ≤ tilt p h a i := by
  calc
    _ ≤ ∑ j, w i j * (h i / a) := by
      unfold rowMass matchedTilt
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i j)
    _ = rowMass w i * (h i / a) := by
      simp only [rowMass, Finset.sum_mul]
    _ ≤ p i * (h i / a) :=
      mul_le_mul_of_nonneg_right (hr i) (div_nonneg (hh i) ha.le)
    _ = tilt p h a i := by unfold tilt; ring

theorem matchedTilt_col_le (w : I → J → ℝ) (q k : J → ℝ) (h : I → ℝ)
    (a b : ℝ) (hb : 0 < b) (hw : ∀ i j, 0 ≤ w i j)
    (hk : ∀ j, 0 ≤ k j) (hc : ∀ j, colMass w j ≤ q j) (j : J) :
    colMass (matchedTilt w h k a b) j ≤ tilt q k b j := by
  calc
    _ ≤ ∑ i, w i j * (k j / b) := by
      unfold colMass matchedTilt
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i j)
    _ = colMass w j * (k j / b) := by
      simp only [colMass, Finset.sum_mul]
    _ ≤ q j * (k j / b) :=
      mul_le_mul_of_nonneg_right (hc j) (div_nonneg (hk j) hb.le)
    _ = tilt q k b j := by unfold tilt; ring

/-- A matched pair earns a reward at most the gap it removes from the global
oscillation. Unmatched mass is charged the entire global oscillation. -/
theorem matched_reward_bound (p u : I → ℝ) (q v : J → ℝ)
    (w reward : I → J → ℝ) (lo hi : ℝ)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, rowMass w i ≤ p i) (hc : ∀ j, colMass w j ≤ q j)
    (hu : ∀ i, lo ≤ u i ∧ u i ≤ hi)
    (hv : ∀ j, lo ≤ v j ∧ v j ≤ hi)
    (hpair : ∀ i j, 0 < w i j → |u i - v j| + reward i j ≤ hi - lo) :
    |expectation p u - expectation q v| + rewardMass w reward ≤ hi - lo := by
  let r : I → ℝ := fun i => p i - rowMass w i
  let s : J → ℝ := fun j => q j - colMass w j
  have hr0 : ∀ i, 0 ≤ r i := fun i => sub_nonneg.mpr (hr i)
  have hs0 : ∀ j, 0 ≤ s j := fun j => sub_nonneg.mpr (hc j)
  have hrows : (∑ i, rowMass w i) = mass w := rfl
  have hcols : (∑ j, colMass w j) = mass w := by
    unfold colMass mass
    exact Finset.sum_comm
  have hrmass : (∑ i, r i) = 1 - mass w := by
    simp only [r, Finset.sum_sub_distrib, hp, hrows]
  have hsmass : (∑ j, s j) = 1 - mass w := by
    simp only [s, Finset.sum_sub_distrib, hq, hcols]
  have hleft : expectation p u =
      (∑ i, r i * u i) + ∑ i, ∑ j, w i j * u i := by
    unfold expectation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    dsimp [r, rowMass]
    ring
  have hswap : (∑ i, ∑ j, w i j * v j) = ∑ j, ∑ i, w i j * v j :=
    Finset.sum_comm
  have hright : expectation q v =
      (∑ j, s j * v j) + ∑ i, ∑ j, w i j * v j := by
    unfold expectation
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    dsimp [s, colMass]
    ring
  have hru : (∑ i, r i * u i) ≤ (1 - mass w) * hi := by
    calc
      _ ≤ ∑ i, r i * hi := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hu i).2 (hr0 i)
      _ = _ := by rw [← Finset.sum_mul, hrmass]
  have hrl : (1 - mass w) * lo ≤ ∑ i, r i * u i := by
    calc
      _ = ∑ i, r i * lo := by rw [← Finset.sum_mul, hrmass]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hu i).1 (hr0 i)
  have hsu : (∑ j, s j * v j) ≤ (1 - mass w) * hi := by
    calc
      _ ≤ ∑ j, s j * hi := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hv j).2 (hs0 j)
      _ = _ := by rw [← Finset.sum_mul, hsmass]
  have hsl : (1 - mass w) * lo ≤ ∑ j, s j * v j := by
    calc
      _ = ∑ j, s j * lo := by rw [← Finset.sum_mul, hsmass]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hv j).1 (hs0 j)
  have hplus : ∀ i j, w i j * (u i - v j + reward i j) ≤
      w i j * (hi - lo) := by
    intro i j
    by_cases hz : w i j = 0
    · simp [hz]
    · have hpos : 0 < w i j := lt_of_le_of_ne (hw i j) (Ne.symm hz)
      apply mul_le_mul_of_nonneg_left _ (hw i j)
      linarith [le_abs_self (u i - v j), hpair i j hpos]
  have hminus : ∀ i j, w i j * (v j - u i + reward i j) ≤
      w i j * (hi - lo) := by
    intro i j
    by_cases hz : w i j = 0
    · simp [hz]
    · have hpos : 0 < w i j := lt_of_le_of_ne (hw i j) (Ne.symm hz)
      apply mul_le_mul_of_nonneg_left _ (hw i j)
      linarith [neg_le_abs (u i - v j), hpair i j hpos]
  have hup : (∑ i, ∑ j, w i j * u i) -
      (∑ i, ∑ j, w i j * v j) + rewardMass w reward ≤ mass w * (hi - lo) := by
    calc
      _ = ∑ i, ∑ j, w i j * (u i - v j + reward i j) := by
        simp only [rewardMass, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, w i j * (hi - lo) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hplus i j
      _ = _ := by simp only [mass, Finset.sum_mul]
  have hdown : (∑ i, ∑ j, w i j * v j) -
      (∑ i, ∑ j, w i j * u i) + rewardMass w reward ≤ mass w * (hi - lo) := by
    calc
      _ = ∑ i, ∑ j, w i j * (v j - u i + reward i j) := by
        simp only [rewardMass, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, w i j * (hi - lo) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hminus i j
      _ = _ := by simp only [mass, Finset.sum_mul]
  have hupper : expectation p u - expectation q v ≤ hi - lo - rewardMass w reward := by
    rw [hleft, hright]
    nlinarith only [hru, hsl, hup]
  have hlower : -(hi - lo - rewardMass w reward) ≤ expectation p u - expectation q v := by
    rw [hleft, hright]
    nlinarith only [hsu, hrl, hdown]
  have habs := abs_le.mpr ⟨hlower, hupper⟩
  linarith only [habs]

/-- The two normalizing constants need not agree or have a uniform lower bound. -/
theorem survival_reward_bound (p h u : I → ℝ) (q k v : J → ℝ)
    (w reward : I → J → ℝ) (lo hi : ℝ)
    (ha : 0 < survival p h) (hb : 0 < survival q k)
    (hw : ∀ i j, 0 ≤ w i j) (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (hr : ∀ i, rowMass w i ≤ p i) (hc : ∀ j, colMass w j ≤ q j)
    (hu : ∀ i, lo ≤ u i ∧ u i ≤ hi)
    (hv : ∀ j, lo ≤ v j ∧ v j ≤ hi)
    (hpair : ∀ i j, 0 < w i j → |u i - v j| + reward i j ≤ hi - lo) :
    |expectation (tilt p h (survival p h)) u -
      expectation (tilt q k (survival q k)) v| +
      rewardMass (matchedTilt w h k (survival p h) (survival q k)) reward ≤ hi - lo := by
  apply matched_reward_bound
  · exact tilt_total p h ha
  · exact tilt_total q k hb
  · exact matchedTilt_nonneg w h k _ _ ha hb hw hh hk
  · exact matchedTilt_row_le w p h k _ _ ha hw hh hr
  · exact matchedTilt_col_le w q k h _ _ hb hw hk hc
  · exact hu
  · exact hv
  · intro i j hpos
    apply hpair i j
    have hz : w i j ≠ 0 := by
      intro hzero
      simp [matchedTilt, hzero] at hpos
    exact lt_of_le_of_ne (hw i j) (Ne.symm hz)

/-- Cancellation of intermediate survival factors in a genuine composition. -/
theorem survival_composition (p q H : I → ℝ) (z a : ℝ)
    (ha : a ≠ 0) (hH : ∀ i, H i ≠ 0) :
    (∑ i, (p i * H i / a) * (q i * z / H i)) =
      (∑ i, p i * q i) * z / a := by
  calc
    _ = ∑ i, p i * q i * z / a := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ha, hH i] <;> ring
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Observable perturbations cost their two separate absolute errors. -/
theorem pair_error_charge (x y x' y' gain D e f : ℝ)
    (h : |x - y| + gain ≤ D)
    (hx : |x' - x| ≤ e) (hy : |y' - y| ≤ f) :
    |x' - y'| + gain ≤ D + e + f := by
  have h1 : |x' - y'| ≤ |x' - x| + |x - y'| := abs_sub_le _ _ _
  have h2 : |x - y'| ≤ |x - y| + |y - y'| := abs_sub_le _ _ _
  rw [abs_sub_comm y y'] at h2
  linarith

/-- Finite multiscale debt accounting, without fixed contraction factors. -/
theorem clock_debt (D G E : ℕ → ℝ)
    (h : ∀ n, D (n + 1) + G n ≤ D n + E n) (n : ℕ) :
    D n + (∑ k ∈ Finset.range n, G k) ≤
      D 0 + ∑ k ∈ Finset.range n, E k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [h n]

/-- A persistent positive oscillation must pay the cumulative matched gain. -/
theorem persistent_floor_cost (D c E : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (hc : ∀ k, 0 ≤ c k) (hn : 0 ≤ D n)
    (hf : ∀ k < n, δ ≤ D k)
    (h : ∀ k, D (k + 1) + c k * D k ≤ D k + E k) :
    δ * (∑ k ∈ Finset.range n, c k) ≤ D 0 + ∑ k ∈ Finset.range n, E k := by
  have hdebt := clock_debt D (fun k => c k * D k) E h n
  have hsum : (∑ k ∈ Finset.range n, c k * δ) ≤
      ∑ k ∈ Finset.range n, c k * D k :=
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hf k (Finset.mem_range.mp hk)) (hc k)
  rw [← Finset.sum_mul] at hsum
  rw [mul_comm (∑ k ∈ Finset.range n, c k) δ] at hsum
  linarith

/-- Shared weight for rows (1/2,1/2,0), (1/2,0,1/2) after survival
weights (t,1,1). The scalar normalizations are exact. -/
theorem rare_shared_port_normalization (t : ℝ) (ht : 0 < t) :
    ((1 / 2 : ℝ) * t) / ((1 / 2 : ℝ) * t + 1 / 2) = t / (t + 1) ∧
    (1 / 2 : ℝ) / ((1 / 2 : ℝ) * t + 1 / 2) = 1 / (t + 1) := by
  have h1 : (1 / 2 : ℝ) * t + 1 / 2 ≠ 0 := by positivity
  have h2 : t + 1 ≠ 0 := by positivity
  constructor <;> field_simp [h1, h2] <;> ring

theorem rare_shared_port_overlap (t : ℝ) (ht : 0 < t) :
    min (1 / 2 : ℝ) (1 / 2) + min (1 / 2 : ℝ) 0 + min 0 (1 / 2 : ℝ) = 1 / 2 ∧
    min (t / (t + 1)) (t / (t + 1)) + min (1 / (t + 1)) 0 +
      min 0 (1 / (t + 1)) = t / (t + 1) := by
  have h0 : 0 ≤ 1 / (t + 1) := by positivity
  constructor
  · norm_num [min_def]
  · rw [min_self, min_eq_right h0, min_eq_left h0, add_zero, add_zero]

theorem no_raw_overlap_floor (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t / (t + 1) < ε := by
  refine ⟨ε, he, ?_⟩
  apply (div_lt_iff₀ (show 0 < ε + 1 by linarith)).2
  nlinarith [mul_pos he he]

end MarkedSurvivalCoupling


namespace MarkedSurvivalCoupling

open scoped BigOperators
open MeasureTheory

/-- Two-event projective cross-ratio control. The proof needs no positivity
of the individual event masses, so zero-mass events are allowed. -/
theorem binary_cross_ratio (x y s : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hs : 1 ≤ s)
    (h : x * (1 - y) ≤ s^2 * y * (1 - x)) :
    (s + 1) * (x - y) ≤ s - 1 := by
  by_contra! hn
  have hle : x - y ≤ 1 := by linarith [hx.2, hy.1]
  have hquad : 4 * y * (1 - x) ≤ (1 - (x - y))^2 := by
    nlinarith [sq_nonneg (y - (1 - x))]
  have hs0 : 0 ≤ s^2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s + 1 by linarith)]
  have hb := mul_le_mul_of_nonneg_left hquad hs0
  have hc : 4 * (x - y) ≤ (s^2 - 1) * (1 - (x - y))^2 := by
    nlinarith only [h, hb]
  have hp : 0 < (s + 1) - (s - 1) * (x - y) := by
    have hh := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hs)
    linarith
  have hneg := mul_neg_of_neg_of_pos
    (show (s - 1) - (s + 1) * (x - y) < 0 by linarith) hp
  nlinarith only [hc, hneg]

theorem binary_cross_ratio_abs (x y s : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hs : 1 ≤ s)
    (hxy : x * (1 - y) ≤ s^2 * y * (1 - x))
    (hyx : y * (1 - x) ≤ s^2 * x * (1 - y)) :
    |x - y| ≤ (s - 1) / (s + 1) := by
  have hspos : 0 < s + 1 := by linarith
  have h1 : x - y ≤ (s - 1) / (s + 1) := by
    apply (le_div_iff₀ hspos).2
    simpa [mul_comm] using binary_cross_ratio x y s hx hy hs hxy
  have h2 : y - x ≤ (s - 1) / (s + 1) := by
    apply (le_div_iff₀ hspos).2
    simpa [mul_comm] using binary_cross_ratio y x s hy hx hs hyx
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Sharp projective comparison of two normalized split masses. -/
theorem four_mass_cross_ratio (a b c d s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : 0 < a + b) (hcd : 0 < c + d) (hs : 1 ≤ s)
    (h1 : a * d ≤ s^2 * c * b) (h2 : c * b ≤ s^2 * a * d) :
    |a / (a + b) - c / (c + d)| ≤ (s - 1) / (s + 1) := by
  let x := a / (a + b)
  let y := c / (c + d)
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨div_nonneg ha hab.le,
    (div_le_one hab).2 (by linarith)⟩
  have hy : 0 ≤ y ∧ y ≤ 1 := ⟨div_nonneg hc hcd.le,
    (div_le_one hcd).2 (by linarith)⟩
  have hx' : 1 - x = b / (a + b) := by
    dsimp [x]
    field_simp [ne_of_gt hab] <;> ring
  have hy' : 1 - y = d / (c + d) := by
    dsimp [y]
    field_simp [ne_of_gt hcd] <;> ring
  have hn : 0 ≤ (a+b)⁻¹ * (c+d)⁻¹ := by positivity
  have hxy : x * (1-y) ≤ s^2 * y * (1-x) := by
    rw [hx', hy']
    dsimp [x, y]
    calc
      _ = (a*d) * ((a+b)⁻¹ * (c+d)⁻¹) := by
        simp only [div_eq_mul_inv]; ring
      _ ≤ (s^2*c*b) * ((a+b)⁻¹ * (c+d)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 hn
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hyx : y * (1-x) ≤ s^2 * x * (1-y) := by
    rw [hx', hy']
    dsimp [x, y]
    calc
      _ = (c*b) * ((a+b)⁻¹ * (c+d)⁻¹) := by
        simp only [div_eq_mul_inv]; ring
      _ ≤ (s^2*a*d) * ((a+b)⁻¹ * (c+d)⁻¹) :=
        mul_le_mul_of_nonneg_right h2 hn
      _ = _ := by simp only [div_eq_mul_inv]; ring
  exact binary_cross_ratio_abs x y s hx hy hs hxy hyx

/-- A common likelihood-ratio interval controls normalized masses; its
absolute scale is immaterial. L and U can include future survival factors. -/
theorem four_mass_ratio (a b c d L U s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : 0 < a + b) (hcd : 0 < c + d) (hs : 1 ≤ s)
    (hLU : U ≤ s^2 * L)
    (hal : L*c ≤ a) (hau : a ≤ U*c)
    (hbl : L*d ≤ b) (hbu : b ≤ U*d) :
    |a / (a + b) - c / (c + d)| ≤ (s - 1) / (s + 1) := by
  apply four_mass_cross_ratio a b c d s ha hb hc hd hab hcd hs
  · calc
      a*d ≤ U*c*d := mul_le_mul_of_nonneg_right hau hd
      _ ≤ (s^2*L)*c*d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLU hc) hd
      _ = (s^2*c)*(L*d) := by ring
      _ ≤ _ := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbl
          (show 0 ≤ s^2*c by positivity)
  · calc
      c*b ≤ c*(U*d) := mul_le_mul_of_nonneg_left hbu hc
      _ ≤ c*((s^2*L)*d) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hLU hd) hc
      _ = (s^2*d)*(L*c) := by ring
      _ ≤ (s^2*d)*a := mul_le_mul_of_nonneg_left hal (by positivity)
      _ = _ := by ring

/-- The two-port extremizer attains the projective bound. -/
theorem binary_cross_ratio_sharp (s : ℝ) (hs : 1 ≤ s) :
    let x := s / (s+1)
    let y := 1 / (s+1)
    x*(1-y) = s^2*y*(1-x) ∧ |x-y| = (s-1)/(s+1) := by
  dsimp
  have h : s+1 ≠ 0 := by linarith
  have hxy : 0 ≤ s/(s+1) - 1/(s+1) := by
    have hle := div_le_div_of_nonneg_right hs (show 0 ≤ s+1 by linarith)
    linarith
  rw [abs_of_nonneg hxy]
  constructor <;> field_simp [h] <;> ring

/-- The sharp common mass lower bound for two normalized finite edge laws.
The proof uses the event where the first law exceeds the second. -/
theorem normalized_overlap_lower {E : Type*} [Fintype E]
    (a b : E → ℝ) (L U s : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hat : (∑ i, a i) = 1) (hbt : (∑ i, b i) = 1)
    (hs : 1 ≤ s) (hLU : U ≤ s^2*L)
    (hl : ∀ i, L*b i ≤ a i) (hu : ∀ i, a i ≤ U*b i) :
    2/(s+1) ≤ ∑ i, min (a i) (b i) := by
  classical
  let f : E → ℝ := fun i => if b i ≤ a i then 1 else 0
  have hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i
    by_cases h : b i ≤ a i <;> simp [f, h]
  let a1 := ∑ i, a i * f i
  let a2 := ∑ i, a i * (1-f i)
  let b1 := ∑ i, b i * f i
  let b2 := ∑ i, b i * (1-f i)
  have ha1 : 0 ≤ a1 := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hf i).1
  have ha2 : 0 ≤ a2 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha i) (sub_nonneg.mpr (hf i).2)
  have hb1 : 0 ≤ b1 := Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hf i).1
  have hb2 : 0 ≤ b2 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hb i) (sub_nonneg.mpr (hf i).2)
  have hA : a1+a2 = 1 := by
    dsimp [a1, a2]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, a i := Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := hat
  have hB : b1+b2 = 1 := by
    dsimp [b1, b2]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, b i := Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := hbt
  have hl1 : L*b1 ≤ a1 := by
    dsimp [a1,b1]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hl i) (hf i).1
  have hu1 : a1 ≤ U*b1 := by
    dsimp [a1,b1]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hu i) (hf i).1
  have hl2 : L*b2 ≤ a2 := by
    dsimp [a2,b2]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hl i)
        (sub_nonneg.mpr (hf i).2)
  have hu2 : a2 ≤ U*b2 := by
    dsimp [a2,b2]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hu i)
        (sub_nonneg.mpr (hf i).2)
  have hh := four_mass_ratio a1 a2 b1 b2 L U s ha1 ha2 hb1 hb2
    (by rw [hA]; norm_num) (by rw [hB]; norm_num) hs hLU hl1 hu1 hl2 hu2
  rw [hA, hB, div_one, div_one] at hh
  have heq : (∑ i, min (a i) (b i)) + (a1-b1) = 1 := by
    dsimp [a1,b1]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← hat]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b i ≤ a i
    · simp [f, h, min_eq_right h] <;> ring
    · simp [f, h, min_eq_left (le_of_not_ge h)]
  have hfrac : 1 - (s-1)/(s+1) = 2/(s+1) := by
    field_simp [show s+1 ≠ 0 by linarith] <;> ring
  linarith [le_abs_self (a1-b1)]

/-- Integrating a nonnegative likelihood-ratio sandwich preserves it,
including for arbitrary common survival measures. -/
theorem integral_ratio_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (L U : ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hL : 0 ≤ L)
    (h : ∀ᵐ i ∂μ, 0 ≤ b i ∧ L*b i ≤ a i ∧ a i ≤ U*b i) :
    0 ≤ (∫ i, a i ∂μ) ∧ 0 ≤ (∫ i, b i ∂μ) ∧
      L*(∫ i, b i ∂μ) ≤ (∫ i, a i ∂μ) ∧
      (∫ i, a i ∂μ) ≤ U*(∫ i, b i ∂μ) := by
  have hb0 : ∀ᵐ i ∂μ, 0 ≤ b i := h.mono fun i hi => hi.1
  have ha0 : ∀ᵐ i ∂μ, 0 ≤ a i :=
    h.mono fun i hi => (mul_nonneg hL hi.1).trans hi.2.1
  have hl : (∫ i, L*b i ∂μ) ≤ ∫ i, a i ∂μ :=
    integral_mono_ae (hb.const_mul L) ha (h.mono fun i hi => hi.2.1)
  have hu : (∫ i, a i ∂μ) ≤ ∫ i, U*b i ∂μ :=
    integral_mono_ae ha (hb.const_mul U) (h.mono fun i hi => hi.2.2)
  rw [integral_const_mul] at hl hu
  exact ⟨integral_nonneg_of_ae ha0, integral_nonneg_of_ae hb0, hl, hu⟩

/-- The normalized Poisson density on the unit circle (relative to
normalized arclength), at z in the open disk. -/
noncomputable def diskKernel (z ζ : ℂ) : ℝ :=
  (1-‖z‖^2) / ‖ζ-z‖^2

/-- Exact geometric likelihood-ratio bounds, without an angular mesh. -/
theorem disk_kernel_bounds (z ζ : ℂ) (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    (1-‖z‖)/(1+‖z‖) ≤ diskKernel z ζ ∧
    diskKernel z ζ ≤ (1+‖z‖)/(1-‖z‖) := by
  let r : ℝ := ‖z‖
  let d : ℝ := ‖ζ-z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := hz
  have hlo : 1-r ≤ d := by
    have h : ‖ζ‖ ≤ ‖ζ-z‖ + ‖z‖ := by
      calc
        ‖ζ‖ = ‖ζ-z+z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [hζ] at h
    dsimp [d,r]
    linarith
  have hhi : d ≤ 1+r := by
    dsimp [d,r]
    simpa [hζ] using norm_sub_le ζ z
  have hd : 0 < d := by linarith
  have hd2 : 0 < d^2 := by positivity
  have hlsq : (1-r)^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ d+(1-r) by linarith)]
  have hhsq : d^2 ≤ (1+r)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1+r+d by linarith)]
  change (1-r)/(1+r) ≤ (1-r^2)/d^2 ∧ (1-r^2)/d^2 ≤ (1+r)/(1-r)
  constructor
  · apply (div_le_div_iff₀ (show 0 < 1+r by linarith) hd2).2
    nlinarith only [mul_le_mul_of_nonneg_left hhsq (show 0 ≤ 1-r by linarith)]
  · apply (div_le_div_iff₀ hd2 (show 0 < 1-r by linarith)).2
    nlinarith only [mul_le_mul_of_nonneg_left hlsq (show 0 ≤ 1+r by linarith)]

/-- Actual continuum gate estimate at the level of Poisson integrals.
The measure may already include an arbitrary common future survival weight.
Integrability and positive total masses are explicit hypotheses. -/
theorem disk_conditioned_expectation (z : ℂ) (hz : ‖z‖ < 1)
    (μ : Measure ℂ) (hsupp : ∀ᵐ ζ ∂μ, ‖ζ‖ = 1) (f : ℂ → ℝ)
    (hf : ∀ᵐ ζ ∂μ, 0 ≤ f ζ ∧ f ζ ≤ 1)
    (ha : Integrable (fun ζ => diskKernel z ζ * f ζ) μ)
    (hb : Integrable (fun ζ => diskKernel z ζ * (1-f ζ)) μ)
    (hc : Integrable f μ) (hd : Integrable (fun ζ => 1-f ζ) μ)
    (hK : 0 < ∫ ζ, diskKernel z ζ ∂μ)
    (hM : 0 < ∫ _ : ℂ, (1:ℝ) ∂μ) :
    |(∫ ζ, diskKernel z ζ * f ζ ∂μ)/(∫ ζ, diskKernel z ζ ∂μ) -
      (∫ ζ, f ζ ∂μ)/(∫ _ : ℂ, (1:ℝ) ∂μ)| ≤ ‖z‖ := by
  let r := ‖z‖
  let L := (1-r)/(1+r)
  let U := (1+r)/(1-r)
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := hz
  have hL : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hU : 1 ≤ U := by
    dsimp [U]
    apply (le_div_iff₀ (show 0 < 1-r by linarith)).2
    linarith
  have hLU : U ≤ U^2 * L := by
    dsimp [U,L]
    have h1 : 1-r ≠ 0 := by linarith
    have h2 : 1+r ≠ 0 := by linarith
    apply le_of_eq
    field_simp [h1,h2] <;> ring
  have h1 : ∀ᵐ ζ ∂μ, 0 ≤ f ζ ∧ L*f ζ ≤ diskKernel z ζ*f ζ ∧
      diskKernel z ζ*f ζ ≤ U*f ζ := by
    filter_upwards [hsupp,hf] with ζ hζ hfi
    have h := disk_kernel_bounds z ζ hζ hz
    exact ⟨hfi.1, mul_le_mul_of_nonneg_right h.1 hfi.1,
      mul_le_mul_of_nonneg_right h.2 hfi.1⟩
  have h2 : ∀ᵐ ζ ∂μ, 0 ≤ 1-f ζ ∧
      L*(1-f ζ) ≤ diskKernel z ζ*(1-f ζ) ∧
      diskKernel z ζ*(1-f ζ) ≤ U*(1-f ζ) := by
    filter_upwards [hsupp,hf] with ζ hζ hfi
    have h := disk_kernel_bounds z ζ hζ hz
    have hn := sub_nonneg.mpr hfi.2
    exact ⟨hn, mul_le_mul_of_nonneg_right h.1 hn,
      mul_le_mul_of_nonneg_right h.2 hn⟩
  obtain ⟨ha0,hc0,hal,hau⟩ := integral_ratio_mass μ _ _ L U ha hc hL h1
  obtain ⟨hb0,hd0,hbl,hbu⟩ := integral_ratio_mass μ _ _ L U hb hd hL h2
  have hsumK : (∫ ζ, diskKernel z ζ*f ζ ∂μ) +
      (∫ ζ, diskKernel z ζ*(1-f ζ) ∂μ) = ∫ ζ, diskKernel z ζ ∂μ := by
    rw [← integral_add ha hb]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ζ => by ring
  have hsumM : (∫ ζ, f ζ ∂μ) + (∫ ζ, 1-f ζ ∂μ) = ∫ _ : ℂ, (1:ℝ) ∂μ := by
    rw [← integral_add hc hd]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ζ => by ring
  have hh := four_mass_ratio
    (∫ ζ, diskKernel z ζ*f ζ ∂μ) (∫ ζ, diskKernel z ζ*(1-f ζ) ∂μ)
    (∫ ζ, f ζ ∂μ) (∫ ζ, 1-f ζ ∂μ) L U U
    ha0 hb0 hc0 hd0 (hsumK.symm ▸ hK) (hsumM.symm ▸ hM)
    hU hLU hal hau hbl hbu
  rw [hsumK,hsumM] at hh
  have hfrac : (U-1)/(U+1) = r := by
    have h1 : 1-r ≠ 0 := by linarith
    have h2 : U+1 ≠ 0 := by linarith
    apply (div_eq_iff h2).2
    dsimp [U]
    field_simp [h1] <;> ring
  rw [hfrac] at hh
  exact hh

/-- Prefix-corrected oscillation is nonincreasing when gains are
nonnegative. This includes intervening blocks with zero gain. -/
theorem prefix_corrected_antitone (D c E : ℕ → ℝ)
    (hD : ∀ n, 0 ≤ D n) (hc : ∀ n, 0 ≤ c n)
    (h : ∀ n, D (n+1) + c n * D n ≤ D n + E n) :
    Antitone (fun n => D n - ∑ k ∈ Finset.range n, E k) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Finset.sum_range_succ]
  linarith [h n, mul_nonneg (hc n) (hD n)]

/-- Product-free finite clock estimate. The full error budget enters
additively, while the initial range is divided by accumulated gain. -/
theorem accumulated_gain_rate (D c E : ℕ → ℝ)
    (hD : ∀ n, 0 ≤ D n) (hc : ∀ n, 0 ≤ c n) (hE : ∀ n, 0 ≤ E n)
    (h : ∀ n, D (n+1) + c n * D n ≤ D n + E n) (n : ℕ) :
    D n ≤ (∑ k ∈ Finset.range n, E k) +
      D 0 / (1 + ∑ k ∈ Finset.range n, c k) := by
  let B := ∑ k ∈ Finset.range n, E k
  let C := ∑ k ∈ Finset.range n, c k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => hc k
  have hpos : 0 < 1+C := by linarith
  have hanti := prefix_corrected_antitone D c E hD hc h
  have hfloor : ∀ k < n, D n-B ≤ D k := by
    intro k hk
    have hh := hanti (Nat.le_of_lt hk)
    have hB : 0 ≤ ∑ j ∈ Finset.range k, E j := Finset.sum_nonneg fun j _ => hE j
    dsimp [B] at *
    linarith
  have hs : C*(D n-B) ≤ ∑ k ∈ Finset.range n, c k * D k := by
    dsimp [C]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hfloor k (Finset.mem_range.mp hk)) (hc k)
  have hd := clock_debt D (fun k => c k * D k) E h n
  change D n + (∑ k ∈ Finset.range n, c k * D k) ≤ D 0+B at hd
  change D n ≤ B + D 0/(1+C)
  have hh : D n-B ≤ D 0/(1+C) := by
    apply (le_div_iff₀ hpos).2
    nlinarith only [hs, hd]
  linarith

/-- Every sufficiently late index is small, not just a subsequence,
under divergent gains and vanishing tail error budgets. -/
theorem cumulative_forgetting (D c E : ℕ → ℝ)
    (hD : ∀ n, 0 ≤ D n) (hc : ∀ n, 0 ≤ c n) (hE : ∀ n, 0 ≤ E n)
    (h : ∀ n, D (n+1) + c n * D n ≤ D n + E n)
    (hgain : ∀ m : ℕ, ∀ A : ℝ, ∃ n : ℕ, A < ∑ k ∈ Finset.range n, c (m+k))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, E (m+k)) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, D n < ε := by
  intro ε he
  obtain ⟨m, hm⟩ := htail (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := hgain m (2*D m/ε)
  refine ⟨m+N, ?_⟩
  intro n hn
  let j := n-m
  have hj : N ≤ j := by dsimp [j]; omega
  have hj' : m+j = n := by dsimp [j]; omega
  have hmono : Monotone (fun i : ℕ => ∑ k ∈ Finset.range i, c (m+k)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Finset.sum_range_succ]
    linarith [hc (m+i)]
  have hgainj := lt_of_lt_of_le hN (hmono hj)
  have hshift : ∀ k, D (m+(k+1)) + c (m+k)*D (m+k) ≤ D (m+k)+E (m+k) := by
    intro k
    simpa [Nat.add_assoc] using h (m+k)
  have hr := accumulated_gain_rate (fun k => D (m+k)) (fun k => c (m+k))
    (fun k => E (m+k)) (fun k => hD _) (fun k => hc _) (fun k => hE _) hshift j
  simp only [Nat.add_zero] at hr
  rw [hj'] at hr
  have hC0 : 0 ≤ ∑ k ∈ Finset.range j, c (m+k) := Finset.sum_nonneg fun k _ => hc _
  have hfrac : D m / (1 + ∑ k ∈ Finset.range j, c (m+k)) < ε/2 := by
    apply (div_lt_iff₀ (show 0 < 1 + ∑ k ∈ Finset.range j, c (m+k) by linarith)).2
    have hh := (div_lt_iff₀ he).1 hgainj
    nlinarith only [hh, he]
  linarith [hm j]

end MarkedSurvivalCoupling


namespace MarkedSurvivalCoupling

open scoped BigOperators

/-- Partial edge coverage and projective distortion are separate charges.
A and B are full survival totals; the positive edge totals need not coincide. -/
theorem partial_edge_overlap {F : Type*} [Fintype F]
    (a b : F → ℝ) (A B L U s : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha0 : 0 < ∑ i, a i) (hb0 : 0 < ∑ i, b i)
    (hA : 0 < A) (hB : 0 < B)
    (hs : 1 ≤ s) (hLU : U ≤ s^2*L)
    (hl : ∀ i, L*b i ≤ a i) (hu : ∀ i, a i ≤ U*b i) :
    min ((∑ i, a i)/A) ((∑ i, b i)/B) * (2/(s+1)) ≤
      ∑ i, min (a i/A) (b i/B) := by
  let a0 := ∑ i, a i
  let b0 := ∑ i, b i
  let x : F → ℝ := fun i => a i/a0
  let y : F → ℝ := fun i => b i/b0
  have hx : ∀ i, 0 ≤ x i := fun i => div_nonneg (ha i) ha0.le
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (hb i) hb0.le
  have hxt : (∑ i, x i) = 1 := by
    dsimp [x]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change a0*a0⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt ha0)
  have hyt : (∑ i, y i) = 1 := by
    dsimp [y]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change b0*b0⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt hb0)
  have hratio : ∀ (t v : ℝ), t*(b0/a0)*(v/b0) = t*v/a0 := by
    intro t v
    have h1 : a0 ≠ 0 := ne_of_gt ha0
    have h2 : b0 ≠ 0 := ne_of_gt hb0
    field_simp [h1,h2] <;> ring
  have hxl : ∀ i, (L*(b0/a0))*y i ≤ x i := by
    intro i
    dsimp [x,y]
    rw [hratio]
    exact div_le_div_of_nonneg_right (hl i) ha0.le
  have hxu : ∀ i, x i ≤ (U*(b0/a0))*y i := by
    intro i
    dsimp [x,y]
    rw [hratio]
    exact div_le_div_of_nonneg_right (hu i) ha0.le
  have hLU' : U*(b0/a0) ≤ s^2*(L*(b0/a0)) := by
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_right hLU (div_nonneg hb0.le ha0.le)
  have hnorm := normalized_overlap_lower x y (L*(b0/a0)) (U*(b0/a0))
    s hx hy hxt hyt hs hLU' hxl hxu
  let m := min (a0/A) (b0/B)
  have haA : 0 ≤ a0/A := div_nonneg ha0.le hA.le
  have hbB : 0 ≤ b0/B := div_nonneg hb0.le hB.le
  have hm : 0 ≤ m := le_min haA hbB
  have hpoint : ∀ i, m*min (x i) (y i) ≤ min (a i/A) (b i/B) := by
    intro i
    apply le_min
    · calc
        _ ≤ (a0/A)*min (x i) (y i) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min (hx i) (hy i))
        _ ≤ (a0/A)*x i := mul_le_mul_of_nonneg_left (min_le_left _ _) haA
        _ = _ := by
          dsimp [x]
          have h1 : a0 ≠ 0 := ne_of_gt ha0
          have h2 : A ≠ 0 := ne_of_gt hA
          field_simp [h1,h2] <;> ring
    · calc
        _ ≤ (b0/B)*min (x i) (y i) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min (hx i) (hy i))
        _ ≤ (b0/B)*y i := mul_le_mul_of_nonneg_left (min_le_right _ _) hbB
        _ = _ := by
          dsimp [y]
          have h1 : b0 ≠ 0 := ne_of_gt hb0
          have h2 : B ≠ 0 := ne_of_gt hB
          field_simp [h1,h2] <;> ring
  change m*(2/(s+1)) ≤ _
  calc
    _ ≤ m*(∑ i, min (x i) (y i)) := mul_le_mul_of_nonneg_left hnorm hm
    _ = ∑ i, m*min (x i) (y i) := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hpoint i

theorem matchedTilt_eq_min {I J : Type*} (w : I → J → ℝ)
    (h : I → ℝ) (k : J → ℝ) (a b : ℝ) (i : I) (j : J) (hw : 0 ≤ w i j) :
    matchedTilt w h k a b i j = min (w i j*h i/a) (w i j*k j/b) := by
  have h1 : w i j*h i/a = w i j*(h i/a) := by
    simp only [div_eq_mul_inv]; ring
  have h2 : w i j*k j/b = w i j*(k j/b) := by
    simp only [div_eq_mul_inv]; ring
  rw [h1,h2]
  unfold matchedTilt
  rcases le_total (h i/a) (k j/b) with hle | hle
  · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_left hle hw)]
  · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_left hle hw)]

/-- Realizes the projective coverage certificate in the original
two-carrier matchedTilt construction, with no quotient of labels. -/
theorem projective_matched_mass {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (h : I → ℝ) (k : J → ℝ) (A B L U s : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hs : 1 ≤ s) (hLU : U ≤ s^2*L)
    (hw : ∀ i j, 0 ≤ w i j) (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (ha0 : 0 < ∑ e : I×J, w e.1 e.2*h e.1)
    (hb0 : 0 < ∑ e : I×J, w e.1 e.2*k e.2)
    (hl : ∀ i j, L*(w i j*k j) ≤ w i j*h i)
    (hu : ∀ i j, w i j*h i ≤ U*(w i j*k j)) :
    min ((∑ e : I×J, w e.1 e.2*h e.1)/A)
      ((∑ e : I×J, w e.1 e.2*k e.2)/B) * (2/(s+1)) ≤
      mass (matchedTilt w h k A B) := by
  have hb := partial_edge_overlap
    (fun e : I×J => w e.1 e.2*h e.1)
    (fun e : I×J => w e.1 e.2*k e.2) A B L U s
    (fun e => mul_nonneg (hw e.1 e.2) (hh e.1))
    (fun e => mul_nonneg (hw e.1 e.2) (hk e.2))
    ha0 hb0 hA hB hs hLU (fun e => hl e.1 e.2) (fun e => hu e.1 e.2)
  refine hb.trans_eq ?_
  rw [Fintype.sum_prod_type]
  unfold mass
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (matchedTilt_eq_min w h k A B i j (hw i j)).symm

/-- The gain factors into conditional coverage, projective mixing and
matched observable reward. All actual unmatched mass remains charged. -/
theorem projective_survival_gain {I J : Type*} [Fintype I] [Fintype J]
    (p h u : I → ℝ) (q k v : J → ℝ) (w : I → J → ℝ)
    (lo hi R L U s : ℝ)
    (ha : 0 < survival p h) (hb : 0 < survival q k)
    (hs : 1 ≤ s) (hLU : U ≤ s^2*L) (hR : 0 ≤ R)
    (hw : ∀ i j, 0 ≤ w i j) (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (hr : ∀ i, rowMass w i ≤ p i) (hc : ∀ j, colMass w j ≤ q j)
    (hu : ∀ i, lo ≤ u i ∧ u i ≤ hi)
    (hv : ∀ j, lo ≤ v j ∧ v j ≤ hi)
    (hpair : ∀ i j, 0 < w i j → |u i-v j|+R ≤ hi-lo)
    (ha0 : 0 < ∑ e : I×J, w e.1 e.2*h e.1)
    (hb0 : 0 < ∑ e : I×J, w e.1 e.2*k e.2)
    (hl : ∀ i j, L*(w i j*k j) ≤ w i j*h i)
    (hu' : ∀ i j, w i j*h i ≤ U*(w i j*k j)) :
    |expectation (tilt p h (survival p h)) u -
      expectation (tilt q k (survival q k)) v| +
    (min ((∑ e : I×J, w e.1 e.2*h e.1)/(survival p h))
      ((∑ e : I×J, w e.1 e.2*k e.2)/(survival q k)) * (2/(s+1))) * R ≤ hi-lo := by
  have hmass := projective_matched_mass w h k (survival p h) (survival q k)
    L U s ha hb hs hLU hw hh hk ha0 hb0 hl hu'
  have hbound := survival_reward_bound p h u q k v w (fun _ _ => R)
    lo hi ha hb hw hh hk hr hc hu hv hpair
  have hreward : rewardMass (matchedTilt w h k (survival p h) (survival q k))
      (fun _ _ => R) = mass (matchedTilt w h k (survival p h) (survival q k))*R := by
    simp only [rewardMass, mass, Finset.sum_mul]
  rw [hreward] at hbound
  linarith only [hbound, mul_le_mul_of_nonneg_right hmass hR]

/-- A relative error budget clips the range at a small stationary floor;
no summability of the raw errors is needed. -/
theorem clipped_relative_debt (Dnext D c E δ : ℝ)
    (hc : 0 ≤ c ∧ c ≤ 1) (h : Dnext+c*D ≤ D+E)
    (hE : E ≤ c*δ) :
    max (Dnext-δ) 0 + c*max (D-δ) 0 ≤ max (D-δ) 0 := by
  have hb : Dnext-δ ≤ (1-c)*(D-δ) := by nlinarith only [h,hE]
  have hclip : max (Dnext-δ) 0 ≤ (1-c)*max (D-δ) 0 := by
    apply max_le
    · exact hb.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hc.2]))
    · exact mul_nonneg (by linarith [hc.2]) (le_max_right _ _)
  nlinarith only [hclip]

/-- Even nonsummable errors are harmless if their eventual ratio to gain
vanishes. At a zero-gain block the hypothesis requires nonpositive error. -/
theorem cumulative_relative_forgetting (D c E : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1)
    (h : ∀ n, D (n+1)+c n*D n ≤ D n+E n)
    (hgain : ∀ m : ℕ, ∀ A : ℝ, ∃ n : ℕ, A < ∑ k ∈ Finset.range n, c (m+k))
    (hrel : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ n ≥ m, E n ≤ c n*δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, D n < ε := by
  intro ε he
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨m,hm⟩ := hrel δ hδ
  let X : ℕ → ℝ := fun k => max (D (m+k)-δ) 0
  let C : ℕ → ℝ := fun k => c (m+k)
  have hX : ∀ k, 0 ≤ X k := fun k => le_max_right _ _
  have hC : ∀ k, 0 ≤ C k := fun k => (hc _).1
  have hstep : ∀ k, X (k+1)+C k*X k ≤ X k + (fun _ : ℕ => (0:ℝ)) k := by
    intro k
    dsimp [X,C]
    rw [add_zero, Nat.add_assoc]
    exact clipped_relative_debt _ _ _ _ δ (hc (m+k)) (h (m+k))
      (hm (m+k) (by omega))
  have hgain' : ∀ j : ℕ, ∀ A : ℝ, ∃ n : ℕ, A < ∑ k ∈ Finset.range n, C (j+k) := by
    intro j A
    obtain ⟨n,hn⟩ := hgain (m+j) A
    exact ⟨n, by simpa [C,Nat.add_assoc] using hn⟩
  have htail : ∀ η : ℝ, 0 < η → ∃ j : ℕ, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (fun _ : ℕ => (0:ℝ)) (j+k)) < η := by
    intro η hη
    exact ⟨0, fun n => by simpa using hη⟩
  obtain ⟨N,hN⟩ := cumulative_forgetting X C (fun _ => 0) hX hC
    (fun _ => le_rfl) hstep hgain' htail δ hδ
  refine ⟨m+N, ?_⟩
  intro n hn
  have hj : N ≤ n-m := by omega
  have hmn : m+(n-m)=n := by omega
  have hx := hN (n-m) hj
  dsimp [X] at hx
  rw [hmn] at hx
  have hh := le_max_left (D n-δ) (0:ℝ)
  dsimp [δ] at *
  linarith

/-- Normalized transport cannot see a common positive scale. -/
theorem survival_scale {I : Type*} [Fintype I] (p h : I → ℝ) (λ : ℝ) :
    survival (fun i => λ*p i) h = λ*survival p h := by
  unfold survival
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem tilt_scale_invariant {I : Type*} [Fintype I]
    (p h : I → ℝ) (λ : ℝ) (hλ : 0 < λ) (ha : 0 < survival p h) (i : I) :
    tilt (fun j => λ*p j) h (survival (fun j => λ*p j) h) i =
      tilt p h (survival p h) i := by
  rw [survival_scale]
  unfold tilt
  field_simp [ne_of_gt hλ, ne_of_gt ha] <;> ring

/-- A discrete Dirichlet response scales with the edge conductances,
in contrast to normalized hitting laws. -/
noncomputable def edgeEnergy {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j*(u i-v j)^2

theorem edgeEnergy_scale {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) (λ : ℝ) :
    edgeEnergy (fun i j => λ*w i j) u v = λ*edgeEnergy w u v := by
  unfold edgeEnergy
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

end MarkedSurvivalCoupling


namespace MarkedSurvivalCoupling

open scoped BigOperators
open InnerProductSpace

/-- Identification with Mathlib's Poisson kernel on the actual unit circle. -/
theorem diskKernel_eq_mathlib (z ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Complex.poissonKernel 0 z ζ = diskKernel z ζ := by
  simp [Complex.poissonKernel, diskKernel, hζ]

/-- A direct harmonic-function gate: Harnack control of actual
nonnegative harmonic exit observables, not an assumed finite kernel.
Uses the pinned Mathlib harmonic Poisson representation. -/
theorem harmonic_gate_harnack (f : ℂ → ℝ)
    (hf : HarmonicContOnCl f (Metric.ball (0:ℂ) 1))
    (hf0 : ∀ ζ ∈ Metric.sphere (0:ℂ) 1, 0 ≤ f ζ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    0 ≤ f 0 ∧ (1-‖z‖)/(1+‖z‖)*f 0 ≤ f z ∧
      f z ≤ (1+‖z‖)/(1-‖z‖)*f 0 := by
  let L := (1-‖z‖)/(1+‖z‖)
  let U := (1+‖z‖)/(1-‖z‖)
  have hzc : z ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hfc : ContinuousOn f (Metric.sphere (0:ℂ) 1) :=
    hf.continuousOn_ball.mono Metric.sphere_subset_closedBall
  have hfi : CircleIntegrable f 0 1 :=
    ContinuousOn.circleIntegrable (by norm_num) hfc
  have hcontK : ContinuousOn (Complex.poissonKernel 0 z) (Metric.sphere (0:ℂ) 1) := by
    unfold Complex.poissonKernel
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro ζ hζ
      have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hne : ζ ≠ z := by
        intro he
        rw [he] at hζn
        linarith
      simpa only [sub_zero] using
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hKi : CircleIntegrable (Complex.poissonKernel 0 z • f) 0 1 :=
    hfi.smul_of_continuousOn (by simpa using hcontK)
  have hm : Real.circleAverage f 0 1 = f 0 :=
    HarmonicContOnCl.circleAverage_eq (R:=1) (by simpa using hf)
  have hp : Real.circleAverage (Complex.poissonKernel 0 z • f) 0 1 = f z :=
    hf.circleAverage_poissonKernel_smul hzc
  have h0 : 0 ≤ Real.circleAverage f 0 1 :=
    Real.circleAverage_nonneg_of_nonneg (by simpa using hf0)
  have hlow : Real.circleAverage (L • f) 0 1 ≤
      Real.circleAverage (Complex.poissonKernel 0 z • f) 0 1 := by
    apply Real.circleAverage_mono hfi.const_smul hKi
    intro ζ hζ
    have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hfn : 0 ≤ f ζ := hf0 ζ (by simpa using hζ)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [diskKernel_eq_mathlib z ζ hζn]
    exact mul_le_mul_of_nonneg_right (disk_kernel_bounds z ζ hζn hz).1 hfn
  have hhigh : Real.circleAverage (Complex.poissonKernel 0 z • f) 0 1 ≤
      Real.circleAverage (U • f) 0 1 := by
    apply Real.circleAverage_mono hKi hfi.const_smul
    intro ζ hζ
    have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hfn : 0 ≤ f ζ := hf0 ζ (by simpa using hζ)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [diskKernel_eq_mathlib z ζ hζn]
    exact mul_le_mul_of_nonneg_right (disk_kernel_bounds z ζ hζn hz).2 hfn
  rw [hm] at h0
  rw [Real.circleAverage_smul, hm, hp] at hlow hhigh
  exact ⟨h0, by simpa only [smul_eq_mul] using hlow,
    by simpa only [smul_eq_mul] using hhigh⟩

/-- A finite family of genuine harmonic port functions has a
survival-uniform common mass floor, independent of the number of ports. -/
theorem harmonic_port_overlap {F : Type*} [Fintype F]
    (u : F → ℂ → ℝ)
    (hu : ∀ i, HarmonicContOnCl (u i) (Metric.ball (0:ℂ) 1))
    (hu0 : ∀ i ζ, ζ ∈ Metric.sphere (0:ℂ) 1 → 0 ≤ u i ζ)
    (htotal : 0 < ∑ i, u i 0)
    (z : ℂ) (hz : ‖z‖ < 1) :
    0 < (∑ i, u i z) ∧
    1-‖z‖ ≤ ∑ i, min (u i z / (∑ j, u j z)) (u i 0 / (∑ j, u j 0)) := by
  let r := ‖z‖
  let L := (1-r)/(1+r)
  let U := (1+r)/(1-r)
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := hz
  have hL : 0 < L := div_pos (by linarith) (by linarith)
  have hU : 1 ≤ U := by
    dsimp [U]
    apply (le_div_iff₀ (show 0 < 1-r by linarith)).2
    linarith
  have hLU : U ≤ U^2*L := by
    dsimp [U,L]
    apply le_of_eq
    field_simp [show 1-r ≠ 0 by linarith,show 1+r ≠ 0 by linarith] <;> ring
  let a : F → ℝ := fun i => u i z
  let b : F → ℝ := fun i => u i 0
  have hg : ∀ i, 0 ≤ b i ∧ L*b i ≤ a i ∧ a i ≤ U*b i :=
    fun i => harmonic_gate_harnack (u i) (hu i) (hu0 i) z hz
  have hb : ∀ i, 0 ≤ b i := fun i => (hg i).1
  have ha : ∀ i, 0 ≤ a i := fun i =>
    (mul_nonneg hL.le (hb i)).trans (hg i).2.1
  have hbt : 0 < ∑ i, b i := htotal
  have hsum : L*(∑ i, b i) ≤ ∑ i, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hg i).2.1
  have hat : 0 < ∑ i, a i := (mul_pos hL hbt).trans_le hsum
  have hh := partial_edge_overlap a b (∑ i, a i) (∑ i, b i) L U U
    ha hb hat hbt hat hbt hU hLU (fun i => (hg i).2.1) (fun i => (hg i).2.2)
  simp only [div_self (ne_of_gt hat), div_self (ne_of_gt hbt), min_self, one_mul] at hh
  have hfrac : 2/(U+1) = 1-r := by
    apply (div_eq_iff (show U+1 ≠ 0 by linarith)).2
    dsimp [U]
    field_simp [show 1-r ≠ 0 by linarith] <;> ring
  rw [hfrac] at hh
  exact ⟨hat,hh⟩

end MarkedSurvivalCoupling
