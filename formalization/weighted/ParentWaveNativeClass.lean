import ParentWaveThinCollar
import ParentWaveIdealHomotopy
import ParentWaveCutRay

/-!
# The every-collar definition on the independent ideal slit completion

Subordination here uses actual open neighborhoods of the entire ideal
base and relative homotopies fixing ideal endpoints. The physical left
class is related to this definition by proved constructions.
-/

namespace ParentWaveNativeClass

open Set Function MarkedSlitTransport ParentWaveIdealBanks ParentWaveIdealHomotopy
open ParentWaveThinReference ParentWaveThinCollar

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Plane subordination to the full ideal left base: every open
neighborhood contains an ideal arc in the same ideal endpoint class. -/
def EveryCollarSubordinate (M : Marking) (Γ : IdealCurve) : Prop :=
  ∀ U : Set (ℂ × ℝ),IsOpen U → leftBase M ⊆ U →
    ∃ Η : IdealCurve,IdealArc M univ Η ∧ range Η ⊆ U ∧ IdealRelHomotopy M Γ Η

/-- The original physical left class genuinely has representatives in
every ideal collar, with the same two ideal endpoints throughout. -/
theorem everyCollarSubordinate_of_leftClass {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) (hleft : LeftClass M (projectCurve Γ)) :
    EveryCollarSubordinate M Γ := by
  intro U hU hbase
  let x : ℝ := (projectCurve Γ initial).re
  let y : ℝ := (projectCurve Γ terminal).re
  have hx : x ∈ Ioo M.first M.second := hΓ.first_end.2.1.2
  have hy : y ∈ Ioo M.first M.second := hΓ.last_end.2.1.2
  obtain ⟨Η,hΗ,hΗU,hΗref,hΗ0,hΗ1⟩ := exists_idealArc_in_neighborhood M hx hy hU hbase
  refine ⟨Η,hΗ,hΗU,(idealRelHomotopy_iff hΓ hΗ).mpr ?_⟩
  obtain ⟨η,hη,hΓη⟩ := hleft
  have hends : η initial = projectCurve Γ initial ∧
      η terminal = projectCurve Γ terminal := by
    obtain ⟨F,_,h1,hfirst,hlast,_⟩ := hΓη
    exact ⟨(h1 initial).symm.trans (hfirst terminal),
      (h1 terminal).symm.trans (hlast terminal)⟩
  apply relSlitHomotopy_trans hΓη
  apply leftReference_relSlitHomotopy hη hΗref
  · rw [hends.1]
    change projectCurve Γ initial = (Η initial).1
    rw [hΗ0]
    apply Complex.ext
    · rfl
    · exact hΓ.first_end.2.1.1
  · rw [hends.2]
    change projectCurve Γ terminal = (Η terminal).1
    rw [hΗ1]
    apply Complex.ext
    · rfl
    · exact hΓ.last_end.2.1.1


/-- A single actual collar already detects the selected winding class:
the collar to the left of the second mark misses the right real ray. -/
theorem leftClass_of_everyCollarSubordinate {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) (hsub : EveryCollarSubordinate M Γ) :
    LeftClass M (projectCurve Γ) := by
  let U : Set (ℂ × ℝ) := {p | p.1.re < M.second}
  have hU : IsOpen U :=
    isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const
  have hbase : leftBase M ⊆ U := fun _ hp => hp.2.2.2
  obtain ⟨Η,hΗ,hΗU,hΓΗ⟩ := hsub U hU hbase
  apply leftClass_of_rel ((idealRelHomotopy_iff hΓ hΗ).mp hΓΗ)
  apply ParentWaveCutRay.leftClass_of_avoids_right_ray M (projectCurve Η)
    hΗ.first_end.2.1 hΗ.last_end.2.1 hΗ.project_lower hΗ.project_upper
  intro t ht
  by_cases him : (projectCurve Η t).im = 0
  · right
    by_contra hre
    have hupper : (projectCurve Η t).re < M.second := hΗU ⟨t,rfl⟩
    exact (hΗ.inside t ht).2
      ⟨him,le_of_not_gt hre,(hupper.trans M.second_lt_right).le⟩
  · exact Or.inl him

/-- Exact equivalence between the independently defined every-collar
ideal class and the original physical relative homotopy class. -/
theorem everyCollarSubordinate_iff {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) :
    EveryCollarSubordinate M Γ ↔ LeftClass M (projectCurve Γ) :=
  ⟨leftClass_of_everyCollarSubordinate hΓ,everyCollarSubordinate_of_leftClass hΓ⟩

/-- For an independently specified proper ideal arc, parenthood is
precisely subordination to the complete ideal left base. -/
theorem parentLeaf_iff_everyCollarSubordinate {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) :
    ParentLeaf M D (projectCurve Γ) ↔ EveryCollarSubordinate M Γ :=
  hΓ.project_parentLeaf_iff.trans (everyCollarSubordinate_iff hΓ).symm

end
end ParentWaveNativeClass
