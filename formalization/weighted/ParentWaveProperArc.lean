import MarkedSlitTransport
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper arcs on the literal slit surface

The open part of every canonical parent leaf is a proper closed embedding
into the actual domain minus its marked slit. This verifies geometric
properness independently of the bank and homotopy predicates: compact
subsets of the open surface have compact preimages, and the embedded
trace is relatively closed in that surface.
-/

namespace ParentWaveProperArc

open Set Function Topology MarkedSlitTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The ending electrode is a literal subset of the removed slit. -/
theorem ends_mem_slit {M : Marking} {z : ℂ} (hz : M.ends z) : z ∈ M.slit :=
  ⟨hz.1,le_trans M.left_lt_first.le hz.2.1.le,
    le_trans hz.2.2.le M.second_lt_right.le⟩

/-- A parent leaf meets the open slit surface at precisely its open
parameter interval, including when its physical endpoints coincide. -/
theorem preimage_surface_eq {M : Marking} {D : Set ℂ} {γ : Curve}
    (hγ : ParentLeaf M D γ) : γ ⁻¹' (D \ M.slit) = parameterInterior := by
  ext t
  constructor
  · intro ht
    have h0 : (t : ℝ) ≠ 0 := by
      intro he
      have hti : t = initial := Subtype.ext he
      apply ht.2
      simpa only [hti] using ends_mem_slit hγ.first_end
    have h1 : (t : ℝ) ≠ 1 := by
      intro he
      have htt : t = terminal := Subtype.ext he
      apply ht.2
      simpa only [htt] using ends_mem_slit hγ.last_end
    exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),lt_of_le_of_ne t.2.2 h1⟩
  · intro ht
    exact ⟨hγ.inside t ht,hγ.avoids t ht⟩

/-- The actual interior path has values in the physical slit surface. -/
def interiorCurve {M : Marking} {D : Set ℂ} {γ : Curve} (hγ : ParentLeaf M D γ) :
    C(parameterInterior, ↥(D \ M.slit)) :=
  ⟨fun t => ⟨γ t,⟨hγ.inside t t.2,hγ.avoids t t.2⟩⟩,
    (γ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Geometric properness is a proved property of every actual parent
leaf, with no finite-length, smoothness, or boundary parametrization hypothesis. -/
theorem interiorCurve_isProperMap {M : Marking} {D : Set ℂ} {γ : Curve}
    (hγ : ParentLeaf M D γ) : IsProperMap (interiorCurve hγ) := by
  have hp := γ.continuous.isProperMap.restrictPreimage (D \ M.slit)
  let e := Homeomorph.setCongr (preimage_surface_eq hγ).symm
  have heq : (interiorCurve hγ : parameterInterior → ↥(D \ M.slit)) =
      (D \ M.slit).restrictPreimage γ ∘ e := by
    rfl
  rw [heq]
  exact hp.comp e.isProperMap

/-- Simplicity of the canonical open trace gives an injective path on
the actual surface. -/
theorem interiorCurve_injective {M : Marking} {D : Set ℂ} {γ : Curve}
    (hγ : ParentLeaf M D γ) : Injective (interiorCurve hγ) := by
  intro s t h
  apply Subtype.ext
  exact hγ.simple s.2 t.2 (congrArg Subtype.val h)

/-- Each actual parent leaf is a closed embedded proper arc in the
physical slit surface, in the standard topological sense. -/
theorem interiorCurve_isClosedEmbedding {M : Marking} {D : Set ℂ} {γ : Curve}
    (hγ : ParentLeaf M D γ) : IsClosedEmbedding (interiorCurve hγ) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (interiorCurve hγ).continuous (interiorCurve_injective hγ)
      (interiorCurve_isProperMap hγ).isClosedMap

/-- The embedded proper arc has exactly the canonical geometric trace. -/
theorem interiorCurve_trace {M : Marking} {D : Set ℂ} {γ : Curve}
    (hγ : ParentLeaf M D γ) :
    Subtype.val '' range (interiorCurve hγ) = interiorTrace γ := by
  ext z
  constructor
  · rintro ⟨w,⟨t,rfl⟩,rfl⟩
    exact ⟨t,t.2,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨interiorCurve hγ ⟨t,ht⟩,⟨⟨t,ht⟩,rfl⟩,rfl⟩

end
end ParentWaveProperArc
