import Mathlib

/-!
# Native physical stationary marked-component incidence

Statement pin only. The analytic data live in the complex plane.
See the contribution note for the exact source correspondence and the
remaining non-LC carrier identification boundary.
-/

namespace KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE

open Set Function Filter Topology
open Classical
noncomputable section

/-- A conformal disk in the plane, by a biholomorphic disk coordinate. -/
def IsConformalDisk (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∃ h : ℂ → ℂ,
    BijOn h (Metric.ball (0 : ℂ) 1) U ∧
    DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0

/-- A Jordan disk as the image of the unit disk by a plane homeomorphism. -/
def IsJordanDisk (U : Set ℂ) : Prop :=
  ∃ h : ℂ ≃ₜ ℂ, h '' Metric.ball (0 : ℂ) 1 = U

/-- Holomorphic proper degree two, with the single branch point.
Compact preimages are relative to the source disk. -/
def IsDoubleBranchedCover (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ MapsTo f U V ∧
  (∀ C : Set ℂ, IsCompact C → C ⊆ V → IsCompact (U ∩ f ⁻¹' C)) ∧
  ∃ c ∈ U, deriv f c = 0 ∧
    (∀ x ∈ U, deriv f x = 0 ↔ x = c) ∧
    (U ∩ f ⁻¹' {f c} = {c}) ∧
    ∀ y ∈ V, y ≠ f c →
      ∃ x₁ x₂ : ℂ, x₁ ≠ x₂ ∧ U ∩ f ⁻¹' {y} = {x₁, x₂}

/-- An actual quadratic-like map on relatively compact Jordan disks. -/
def IsQuadraticLike (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  IsJordanDisk U ∧ IsJordanDisk V ∧ IsCompact (closure U) ∧
  closure U ⊆ V ∧ IsDoubleBranchedCover f U V

/-- The nonescaping set; values of the total extension outside U play no role. -/
def filledJulia (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  {z | ∀ n : ℕ, (f^[n]) z ∈ U}

end
end KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE
