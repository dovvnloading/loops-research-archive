import QuadraticUniformInverseDisks

/-! # Actual derivative-scaled quadratic orbit estimates

The input scale is fixed before the construction. No uniform
bound on the number of regular orbit steps is needed. -/

namespace H3NormalizedOrbitBudget

open Set Function Filter
open scoped Topology
open LoopsQuadraticTransversality LoopsQuadraticInverseGraphMatching

noncomputable section

def perturbIter (b : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0,z => z
  | n+1,z => perturbIter b n z+b n*(perturbIter b n z)^2

def budget (b : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | n+1 => budget b n+‖b n‖

theorem budget_nonneg (b : ℕ → ℂ) (n : ℕ) : 0 ≤ budget b n := by
  induction n with
  | zero => simp [budget]
  | succ n ih => exact add_nonneg ih (norm_nonneg _)

theorem perturb_zero (b : ℕ → ℂ) (n : ℕ) : perturbIter b n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [perturbIter,ih]

theorem perturb_analytic (b : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (perturbIter b n) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih => exact ih.add (analyticAt_const.mul (ih.pow 2))

/-- The same budget controls both the disk image and the nonlinear
two-point error. The number of steps is not a constant in the estimates. -/
theorem perturb_budget_control (b : ℕ → ℂ) (n : ℕ)
    (h : budget b n ≤ 1/100) :
    (∀ z : ℂ, ‖z‖ ≤ 2 → ‖perturbIter b n z‖ ≤ 2+9*budget b n) ∧
    (∀ z w : ℂ, ‖z‖ ≤ 2 → ‖w‖ ≤ 2 →
      ‖(perturbIter b n z-perturbIter b n w)-(z-w)‖ ≤
        12*budget b n*‖z-w‖) := by
  induction n with
  | zero =>
    constructor
    · intro z hz
      simpa [perturbIter,budget] using hz
    · intro z w _ _
      simp [perturbIter,budget]
  | succ n ih =>
    have hprev : budget b n ≤ 1/100 := by
      have hn := norm_nonneg (b n)
      change budget b n+‖b n‖ ≤ 1/100 at h
      linarith
    obtain ⟨hsize,herr⟩ := ih hprev
    have h3 (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖perturbIter b n z‖ ≤ 3 := by
      linarith [hsize z hz]
    constructor
    · intro z hz
      change ‖perturbIter b n z+b n*(perturbIter b n z)^2‖ ≤
        2+9*(budget b n+‖b n‖)
      have hs : ‖perturbIter b n z‖^2 ≤ 9 := by
        calc
          ‖perturbIter b n z‖^2 ≤ (3:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (h3 z hz) 2
          _ = 9 := by norm_num
      calc
        ‖perturbIter b n z+b n*(perturbIter b n z)^2‖ ≤
            ‖perturbIter b n z‖+‖b n‖*‖perturbIter b n z‖^2 := by
          simpa only [Complex.norm_mul,norm_pow] using
            norm_add_le (perturbIter b n z) (b n*(perturbIter b n z)^2)
        _ ≤ (2+9*budget b n)+‖b n‖*9 :=
          add_le_add (hsize z hz) (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
        _ = 2+9*(budget b n+‖b n‖) := by ring
    · intro z w hz hw
      let u := perturbIter b n z
      let v := perturbIter b n w
      have hD : ‖(u-v)-(z-w)‖ ≤ 12*budget b n*‖z-w‖ := herr z w hz hw
      have hUV : ‖u-v‖ ≤ 2*‖z-w‖ := by
        have he : u-v = (z-w)+((u-v)-(z-w)) := by ring
        calc
          ‖u-v‖ = ‖(z-w)+((u-v)-(z-w))‖ := congrArg norm he
          _ ≤ ‖z-w‖+‖(u-v)-(z-w)‖ := norm_add_le _ _
          _ ≤ ‖z-w‖+12*budget b n*‖z-w‖ := add_le_add_right hD _
          _ ≤ 2*‖z-w‖ := by
            have hh : 1+12*budget b n ≤ 2 := by linarith
            nlinarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (z-w))]
      have hu : ‖u‖ ≤ 3 := h3 z hz
      have hv : ‖v‖ ≤ 3 := h3 w hw
      have hsum : ‖u+v‖ ≤ 6 := (norm_add_le u v).trans (by linarith)
      have hsquares : ‖u^2-v^2‖ ≤ 12*‖z-w‖ := calc
        ‖u^2-v^2‖ = ‖u-v‖*‖u+v‖ := by rw [show u^2-v^2=(u-v)*(u+v) by ring,norm_mul]
        _ ≤ (2*‖z-w‖)*6 := mul_le_mul hUV hsum (norm_nonneg _) (by positivity)
        _ = 12*‖z-w‖ := by ring
      change ‖(u+b n*u^2-(v+b n*v^2))-(z-w)‖ ≤
        12*(budget b n+‖b n‖)*‖z-w‖
      rw [show (u+b n*u^2-(v+b n*v^2))-(z-w) =
        ((u-v)-(z-w))+b n*(u^2-v^2) by ring]
      calc
        ‖((u-v)-(z-w))+b n*(u^2-v^2)‖ ≤
          ‖(u-v)-(z-w)‖+‖b n‖*‖u^2-v^2‖ := by
            simpa only [Complex.norm_mul] using norm_add_le ((u-v)-(z-w)) (b n*(u^2-v^2))
        _ ≤ 12*budget b n*‖z-w‖+‖b n‖*(12*‖z-w‖) :=
          add_le_add hD (mul_le_mul_of_nonneg_left hsquares (norm_nonneg _))
        _ = 12*(budget b n+‖b n‖)*‖z-w‖ := by ring

theorem perturb_deviation_lip (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100)
    (z w : ℂ) (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    ‖(perturbIter b n z-z)-(perturbIter b n w-w)‖ ≤ (1/4)*‖z-w‖ := by
  rw [show (perturbIter b n z-z)-(perturbIter b n w-w) =
    (perturbIter b n z-perturbIter b n w)-(z-w) by ring]
  exact ((perturb_budget_control b n h).2 z w hz hw).trans
    (mul_le_mul_of_nonneg_right (by linarith : 12*budget b n ≤ 1/4) (norm_nonneg _))

theorem perturb_two_sided (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100)
    (z w : ℂ) (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    (3/4)*‖z-w‖ ≤ ‖perturbIter b n z-perturbIter b n w‖ ∧
      ‖perturbIter b n z-perturbIter b n w‖ ≤ (5/4)*‖z-w‖ := by
  let u := perturbIter b n z-perturbIter b n w
  let v := z-w
  have hD : ‖u-v‖ ≤ (1/4)*‖v‖ := by
    have he := perturb_deviation_lip b n h z w hz hw
    rw [show (perturbIter b n z-z)-(perturbIter b n w-w)=u-v by dsimp [u,v]; ring] at he
    exact he
  have h₁ : ‖u‖ ≤ ‖v‖+‖u-v‖ := by
    calc
      ‖u‖ = ‖v+(u-v)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have h₂ : ‖v‖ ≤ ‖u‖+‖u-v‖ := by
    calc
      ‖v‖ = ‖u-(u-v)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  exact ⟨by change (3/4)*‖v‖ ≤ ‖u‖; linarith,
    by change ‖u‖ ≤ (5/4)*‖v‖; linarith⟩

/-- The physical derivative scale, including its complex phase. -/
def orbitScale (c x a : ℂ) : ℕ → ℂ
  | 0 => a
  | n+1 => 2*returnOrbit c x n*orbitScale c x a n

def orbitCoefficient (c x a : ℂ) (n : ℕ) : ℂ :=
  orbitScale c x a n/(2*returnOrbit c x n)

theorem orbitScale_ne_zero (c x a : ℂ) (ha : a ≠ 0) (n : ℕ)
    (hx : ∀ k < n, returnOrbit c x k ≠ 0) : orbitScale c x a n ≠ 0 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    change 2*returnOrbit c x n*orbitScale c x a n ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hx n (by omega)))
      (ih fun k hk => hx k (by omega))

/-- This perturbation polynomial is the actual normalized iterate,
not a stand-in dynamical model. -/
theorem orbit_normalization_exact (c x a z : ℂ) (n : ℕ)
    (hx : ∀ k < n, returnOrbit c x k ≠ 0) :
    returnOrbit c (x+a*z) n =
      returnOrbit c x n+orbitScale c x a n*perturbIter (orbitCoefficient c x a) n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun k hk => hx k (by omega))
    simp only [returnOrbit,orbitScale,perturbIter]
    rw [he]
    unfold orbitCoefficient
    field_simp [hx n (by omega)] <;> ring

/-- The critical step is absorbed into the declared squared physical
source scale, with no loss or guessed normalization. -/
theorem critical_normalization_exact (c a z : ℂ) (n : ℕ)
    (hx : ∀ k < n, returnOrbit c c k ≠ 0) :
    returnOrbit c (a*z) (n+1) =
      returnOrbit c 0 (n+1)+orbitScale c c (a^2) n*
        perturbIter (orbitCoefficient c c (a^2)) n (z^2) := by
  rw [return_shift c (a*z) n,return_shift c 0 n]
  have he : (a*z)^2+c = c+a^2*z^2 := by ring
  rw [he]
  simpa using orbit_normalization_exact c c (a^2) (z^2) n hx

end
end H3NormalizedOrbitBudget
