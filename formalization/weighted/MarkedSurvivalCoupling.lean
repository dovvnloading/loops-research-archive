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
