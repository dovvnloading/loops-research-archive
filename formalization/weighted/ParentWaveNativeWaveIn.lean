import ParentWaveNativeWave
import ParentWaveNativeClassIn

/-!
# Complete native waves in the actual finite slit disk

The native predicate retains the finite outer domain in every collar
homotopy. All Borel families, supports, and full traces transport exactly
between this definition and the original physical disk supremum.
-/

namespace ParentWaveNativeWaveIn

open Set Function MeasureTheory MarkedSlitTransport ParentWaveIdealBanks
open ParentWaveNativeClassIn ParentWaveNativeWave

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Full Borel ideal waves with every collar homotopy inside the stated
physical outer domain. -/
structure NativeWaveIn (M : Marking) (D : Set ℂ) (Ξ : Set IdealCurve) : Prop where
  borel : MeasurableSet (nativeSupport Ξ)
  leaf : ∀ Γ ∈ Ξ,IdealArc M D Γ
  subordinate : ∀ Γ ∈ Ξ,EveryCollarSubordinateIn M D Γ
  disjoint : ∀ Γ ∈ Ξ,∀ Η ∈ Ξ,Γ ≠ Η →
    Disjoint (Γ '' parameterInterior) (Η '' parameterInterior)

theorem NativeWaveIn.forget {M : Marking} {D : Set ℂ} {Ξ : Set IdealCurve}
    (hΞ : NativeWaveIn M D Ξ) : NativeWave M Ξ :=
  ⟨hΞ.borel,fun Γ hΓ => idealArc_mono (hΞ.leaf Γ hΓ) (subset_univ _),
    fun Γ hΓ => (hΞ.subordinate Γ hΓ).forget,hΞ.disjoint⟩

/-- Projection preserves the physical outer domain for every complete
native wave, not merely for a selected representative. -/
theorem NativeWaveIn.project_parentWave {M : Marking} {D : Set ℂ} {Ξ : Set IdealCurve}
    (hΞ : NativeWaveIn M D Ξ) : ParentWave M D (projectFamily Ξ) := by
  have hp := hΞ.forget.project_parentWave
  refine ⟨hp.borel,?_,hp.disjoint⟩
  rintro γ ⟨Γ,hΓ,rfl⟩
  exact { hp.leaf (projectCurve Γ) ⟨Γ,hΓ,rfl⟩ with
    inside := fun t ht => ((hΞ.leaf Γ hΓ).inside t ht).1 }

/-- Every full physical parent wave in a sufficiently large target disk
lifts to a full native wave with homotopies confined to the same disk. -/
theorem exists_nativeWaveIn_ball {M : Marking} {R B : ℝ} {Γ : Set Curve}
    (hΓ : ParentWave M (Metric.ball (0:ℂ) B) Γ)
    (hR : 0 < R) (hl : |M.left| ≤ R) (hr : |M.right| ≤ R)
    (hB : 2*(R+1) < B) :
    ∃ Ξ : Set IdealCurve,NativeWaveIn M (Metric.ball (0:ℂ) B) Ξ ∧ projectFamily Ξ = Γ := by
  let hp := hΓ.mono (subset_univ _)
  have hnative := liftFamily_nativeWave hp
  refine ⟨liftFamily hp,?_,projectFamily_liftFamily hp⟩
  refine ⟨hnative.borel,?_,?_,hnative.disjoint⟩
  · rintro Η ⟨γ,hγ,rfl⟩
    exact liftCurve_idealArc (hΓ.leaf γ hγ)
  · rintro Η ⟨γ,hγ,rfl⟩
    apply (parentLeaf_iff_everyCollarSubordinateIn_ball
      (liftCurve_idealArc (hΓ.leaf γ hγ)) hR hl hr hB).mp
    exact hΓ.leaf γ hγ

/-- Exact equality of complete family classes in the physical disk. -/
theorem parentWave_ball_iff_exists_nativeWaveIn (M : Marking) (Γ : Set Curve)
    {R B : ℝ} (hR : 0 < R) (hl : |M.left| ≤ R) (hr : |M.right| ≤ R)
    (hB : 2*(R+1) < B) :
    ParentWave M (Metric.ball (0:ℂ) B) Γ ↔
      ∃ Ξ : Set IdealCurve,NativeWaveIn M (Metric.ball (0:ℂ) B) Ξ ∧ projectFamily Ξ = Γ := by
  constructor
  · intro hΓ
    exact exists_nativeWaveIn_ball hΓ hR hl hr hB
  · rintro ⟨Ξ,hΞ,rfl⟩
    exact hΞ.project_parentWave

/-- Native finite-domain width, using all proper Borel waves and the
literal physical traces of their ideal paths. -/
def nativeWidthIn (M : Marking) (D : Set ℂ) : ENNReal :=
  ⨆ Ξ : Set IdealCurve,⨆ (_ : NativeWaveIn M D Ξ),SlitWaveModulus.modulus (nativeTraces Ξ)

/-- The native disk supremum is exactly the canonical physical disk
supremum, including the full Borel family and every within-disk homotopy. -/
theorem nativeWidthIn_ball_eq_parent_width (M : Marking)
    {R B : ℝ} (hR : 0 < R) (hl : |M.left| ≤ R) (hr : |M.right| ≤ R)
    (hB : 2*(R+1) < B) :
    nativeWidthIn M (Metric.ball (0:ℂ) B) = SlitWaveLimit.width M (Metric.ball (0:ℂ) B) := by
  apply le_antisymm
  · apply iSup_le
    intro Ξ
    apply iSup_le
    intro hΞ
    rw [nativeTraces_eq]
    exact SlitWaveLimit.modulus_le_width hΞ.project_parentWave
  · change (⨆ Γ : Set Curve,⨆ (_ : ParentWave M (Metric.ball (0:ℂ) B) Γ),
      SlitWaveModulus.modulus (traces Γ)) ≤ _
    apply iSup_le
    intro Γ
    apply iSup_le
    intro hΓ
    obtain ⟨Ξ,hΞ,he⟩ := exists_nativeWaveIn_ball hΓ hR hl hr hB
    have hw : SlitWaveModulus.modulus (nativeTraces Ξ) ≤ nativeWidthIn M (Metric.ball (0:ℂ) B) :=
      le_iSup_of_le Ξ (le_iSup_of_le hΞ le_rfl)
    simpa only [nativeTraces_eq,he] using hw


/-- Full-family native lifting in an open convex domain, using a proved
within-domain class theorem for every original physical leaf. -/
theorem exists_nativeWaveIn {M : Marking} {D : Set ℂ} {Γ : Set Curve}
    (hΓ : ParentWave M D Γ) (hD : IsOpen D) (hconvex : Convex ℝ D)
    (hbaseD : ∀ p ∈ ParentWaveThinReference.leftBase M,p.1 ∈ D)
    (hclass : ∀ γ : Curve,ParentLeaf M D γ → LeftClassIn M D γ) :
    ∃ Ξ : Set IdealCurve,NativeWaveIn M D Ξ ∧ projectFamily Ξ = Γ := by
  let hp := hΓ.mono (subset_univ _)
  have hnative := liftFamily_nativeWave hp
  refine ⟨liftFamily hp,?_,projectFamily_liftFamily hp⟩
  refine ⟨hnative.borel,?_,?_,hnative.disjoint⟩
  · rintro Η ⟨γ,hγ,rfl⟩
    exact liftCurve_idealArc (hΓ.leaf γ hγ)
  · rintro Η ⟨γ,hγ,rfl⟩
    exact everyCollarSubordinateIn_of_leftClassIn
      (liftCurve_idealArc (hΓ.leaf γ hγ)) hD hconvex hbaseD (hclass γ (hΓ.leaf γ hγ))

/-- Exact native/physical supremum equality in the original domain;
the domain's class bridge is a theorem input, not silently inferred from
its plane projection. -/
theorem nativeWidthIn_eq_parent_width (M : Marking) (D : Set ℂ)
    (hD : IsOpen D) (hconvex : Convex ℝ D)
    (hbaseD : ∀ p ∈ ParentWaveThinReference.leftBase M,p.1 ∈ D)
    (hclass : ∀ γ : Curve,ParentLeaf M D γ → LeftClassIn M D γ) :
    nativeWidthIn M D = SlitWaveLimit.width M D := by
  apply le_antisymm
  · apply iSup_le
    intro Ξ
    apply iSup_le
    intro hΞ
    rw [nativeTraces_eq]
    exact SlitWaveLimit.modulus_le_width hΞ.project_parentWave
  · change (⨆ Γ : Set Curve,⨆ (_ : ParentWave M D Γ),
      SlitWaveModulus.modulus (traces Γ)) ≤ _
    apply iSup_le
    intro Γ
    apply iSup_le
    intro hΓ
    obtain ⟨Ξ,hΞ,he⟩ := exists_nativeWaveIn hΓ hD hconvex hbaseD hclass
    have hw : SlitWaveModulus.modulus (nativeTraces Ξ) ≤ nativeWidthIn M D :=
      le_iSup_of_le Ξ (le_iSup_of_le hΞ le_rfl)
    simpa only [nativeTraces_eq,he] using hw

end
end ParentWaveNativeWaveIn
