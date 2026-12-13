import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Collision energy and width under pushforward

Hilbert-space part of equations (1), (3) and (5) in the Wave density packet.
The admissible classes need not be closed. Pullback and max-push must preserve
admissibility on the original classes. The theorem uses the max-push of the
minimizer only in the target closure. The geometric hypotheses producing
these maps and the pairing identity are separate.
-/

namespace WaveCollisionEnergy

open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- Infimum of squared norms of the admissible classes. -/
def width (S : Set E) : ℝ := sInf ((fun x : E => ‖x‖ ^ 2) '' S)

/-- The infimum is a lower bound even on the closure. -/
theorem width_le_on_closure {S : Set E} {x : E} (hx : x ∈ closure S) :
    width S ≤ ‖x‖ ^ 2 := by
  have h : S ⊆ {y : E | width S ≤ ‖y‖ ^ 2} := by
    intro y hy
    change width S ≤ ‖y‖ ^ 2
    apply csInf_le _ (mem_image_of_mem (fun z : E => ‖z‖ ^ 2) hy)
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact sq_nonneg _
  exact closure_minimal h (isClosed_le continuous_const (continuous_norm.pow 2)) hx

variable [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Project zero onto the closed convex set. This supplies the first
variation inequality even if no admissible class realizes the infimum. -/
theorem extremal_support [CompleteSpace E] {S : Set E}
    (hne : S.Nonempty) (hc : Convex ℝ S) :
    ∃ ρ ∈ closure S, width S = ‖ρ‖ ^ 2 ∧
      ∀ v ∈ closure S, ‖ρ‖ ^ 2 ≤ inner ℝ ρ v := by
  obtain ⟨ρ, hρ, hm⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.mono subset_closure) isClosed_closure.isComplete hc.closure (0 : E)
  have hsupport (v : E) (hv : v ∈ closure S) : ‖ρ‖ ^ 2 ≤ inner ℝ ρ v := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hc.closure hρ).mp hm v hv
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  refine ⟨ρ, hρ, le_antisymm (width_le_on_closure hρ) ?_, hsupport⟩
  apply le_csInf (hne.image (fun x : E => ‖x‖ ^ 2))
  rintro _ ⟨v, hv, rfl⟩
  have h := (hsupport v (subset_closure hv)).trans (real_inner_le_norm ρ v)
  nlinarith [sq_nonneg (‖ρ‖ - ‖v‖)]

/-- Pullback P and the sum over sheets A pair against admissible target
vectors. The continuous maximum B takes source admissible vectors into T.
Only the source space needs completeness. -/
theorem collision_bounds [CompleteSpace E] {S : Set E} {T : Set F}
    (hne : S.Nonempty) (hc : Convex ℝ S) (hw : 0 < width S)
    (P : F → E) (A B : E → F)
    (hp : MapsTo P T S) (hb : MapsTo B S T) (hcont : Continuous B)
    (hpair : ∀ x ∈ closure S, ∀ y ∈ T, inner ℝ x (P y) = inner ℝ (A x) y) :
    ∃ ρ ∈ closure S, width S = ‖ρ‖ ^ 2 ∧
      0 < ‖A ρ‖ ^ 2 ∧ (width S) ^ 2 / ‖A ρ‖ ^ 2 ≤ width T ∧
      width T ≤ ‖B ρ‖ ^ 2 := by
  obtain ⟨ρ, hρ, hwρ, hsupport⟩ := extremal_support hne hc
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨B x, hb hx⟩
  have hprod (y : F) (hy : y ∈ T) : width S ≤ ‖A ρ‖ * ‖y‖ := by
    rw [hwρ]
    have h := hsupport (P y) (subset_closure (hp hy))
    rw [hpair ρ hρ y hy] at h
    exact h.trans (real_inner_le_norm _ _)
  have hA : 0 < ‖A ρ‖ ^ 2 := by
    obtain ⟨y, hy⟩ := hT
    have ha : 0 < ‖A ρ‖ := pos_of_mul_pos_left (hw.trans_le (hprod y hy)) (norm_nonneg y)
    exact pow_pos ha _
  have hB : B ρ ∈ closure T := by
    have hs : S ⊆ B ⁻¹' (closure T) := fun _ hx => subset_closure (hb hx)
    exact closure_minimal hs (isClosed_closure.preimage hcont) hρ
  refine ⟨ρ, hρ, hwρ, hA, ?_, width_le_on_closure hB⟩
  apply le_csInf (hT.image (fun y : F => ‖y‖ ^ 2))
  rintro _ ⟨y, hy, rfl⟩
  apply (div_le_iff₀ hA).mpr
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ hw.le (hprod y hy) 2

/-- Substitute sum energy w+C and maximum energy w-R in the two bounds.
The loss is sandwiched without dividing by the target width. -/
theorem collision_deficit {w t C R : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hl : w ^ 2 / (w + C) ≤ t) (hu : t ≤ w - R) :
    R ≤ w - t ∧ w - t ≤ w * C / (w + C) ∧ w * C / (w + C) ≤ C := by
  have hp : 0 < w + C := add_pos_of_pos_of_nonneg hw hC
  refine ⟨by linarith, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · nlinarith [(div_le_iff₀ hp).mp hl]
  · nlinarith [sq_nonneg C]

end

end WaveCollisionEnergy
