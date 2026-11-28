import ParentWaveIdealBanks
import ParentWaveProperArc

/-!
# Proper embedded arcs in the actual completed slit surface

Compactness of the closed parameter interval implies properness after
restriction to the precise preimage of the open physical surface.
The ideal endpoints lie outside that surface, and no additional
properness or rectifiability hypothesis is used.
-/

namespace ParentWaveIdealProperArc

open Set Function Topology MarkedSlitTransport ParentWaveIdealBanks

noncomputable section

/-- The actual part of the completed surface lying in the physical domain. -/
def nativeSurface (M : Marking) (D : Set ℂ) : Set (ℂ × ℝ) :=
  {p | p ∈ completion M ∧ p.1 ∈ D \ M.slit}

theorem preimage_surface_eq {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) :
    Γ ⁻¹' nativeSurface M D = parameterInterior := by
  ext t
  constructor
  · intro ht
    have h0 : (t:ℝ) ≠ 0 := by
      intro he
      have hti : t = initial := Subtype.ext he
      apply ht.2.2
      simpa only [hti] using ParentWaveProperArc.ends_mem_slit hΓ.first_end.2.1
    have h1 : (t:ℝ) ≠ 1 := by
      intro he
      have htt : t = terminal := Subtype.ext he
      apply ht.2.2
      simpa only [htt] using ParentWaveProperArc.ends_mem_slit hΓ.last_end.2.1
    exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),lt_of_le_of_ne t.2.2 h1⟩
  · intro ht
    exact ⟨hΓ.on_surface t,hΓ.inside t ht⟩

def interiorCurve {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : C(parameterInterior, nativeSurface M D) :=
  ⟨fun t => ⟨Γ t,hΓ.on_surface t,hΓ.inside t t.2⟩,
    (Γ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The native open arc is a proper map in the standard topological sense. -/
theorem interiorCurve_isProperMap {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : IsProperMap (interiorCurve hΓ) := by
  have hp := Γ.continuous.isProperMap.restrictPreimage (nativeSurface M D)
  let e := Homeomorph.setCongr (preimage_surface_eq hΓ).symm
  have heq : (interiorCurve hΓ : parameterInterior → nativeSurface M D) =
      (nativeSurface M D).restrictPreimage Γ ∘ e := by
    rfl
  rw [heq]
  exact hp.comp e.isProperMap

theorem interiorCurve_injective {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : Injective (interiorCurve hΓ) := by
  intro s t he
  apply Subtype.ext
  exact hΓ.simple s.2 t.2 (congrArg Subtype.val he)

/-- Every independently defined ideal arc is a proper closed embedding. -/
theorem interiorCurve_isClosedEmbedding {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : IsClosedEmbedding (interiorCurve hΓ) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (interiorCurve hΓ).continuous (interiorCurve_injective hΓ)
      (interiorCurve_isProperMap hΓ).isClosedMap

theorem interiorCurve_trace {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) :
    Subtype.val '' range (interiorCurve hΓ) = Γ '' parameterInterior := by
  ext p
  constructor
  · rintro ⟨q,⟨t,rfl⟩,rfl⟩
    exact ⟨t,t.2,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨interiorCurve hΓ ⟨t,ht⟩,⟨⟨t,ht⟩,rfl⟩,rfl⟩

/-- The actual native proper arc projects to exactly the canonical
physical trace used in all Hausdorff metric integrals. -/
theorem interiorCurve_projected_trace {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) :
    Prod.fst '' (Subtype.val '' range (interiorCurve hΓ)) =
      interiorTrace (projectCurve Γ) := by
  rw [interiorCurve_trace,projectCurve_interiorTrace]

end
end ParentWaveIdealProperArc

