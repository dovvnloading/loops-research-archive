import ParentWaveNativeClass
import SlitWaveLimit

/-!
# Complete ideal waves and their literal physical trace families

The wave predicate is defined on the independent slit completion. Its
support is Borel there, its interior arcs are disjoint there, and its
homotopy condition uses every neighborhood of the actual boundary base.
Projection and lifting preserve complete families and physical traces.
-/

namespace ParentWaveNativeWave

open Set Function MeasureTheory MarkedSlitTransport ParentWaveIdealBanks
open ParentWaveIdealHomotopy ParentWaveNativeClass

noncomputable section

set_option backward.isDefEq.respectTransparency false

def nativeSupport (Ξ : Set IdealCurve) : Set (ℂ × ℝ) :=
  ⋃ Γ ∈ Ξ,Γ '' parameterInterior

/-- Full Borel waves on the independently constructed ideal slit surface. -/
structure NativeWave (M : Marking) (Ξ : Set IdealCurve) : Prop where
  borel : MeasurableSet (nativeSupport Ξ)
  leaf : ∀ Γ ∈ Ξ,IdealArc M univ Γ
  subordinate : ∀ Γ ∈ Ξ,EveryCollarSubordinate M Γ
  disjoint : ∀ Γ ∈ Ξ,∀ Η ∈ Ξ,Γ ≠ Η →
    Disjoint (Γ '' parameterInterior) (Η '' parameterInterior)

def projectFamily (Ξ : Set IdealCurve) : Set Curve := projectCurve '' Ξ

theorem projectFamily_support (Ξ : Set IdealCurve) :
    MarkedSlitTransport.support (projectFamily Ξ) = Prod.fst '' nativeSupport Ξ := by
  ext z
  simp only [MarkedSlitTransport.support,projectFamily,nativeSupport,mem_iUnion,mem_image,interiorTrace]
  constructor
  · rintro ⟨γ,⟨Γ,hΓ,rfl⟩,t,ht,rfl⟩
    exact ⟨Γ t,⟨Γ,hΓ,t,ht,rfl⟩,rfl⟩
  · rintro ⟨p,⟨Γ,hΓ,t,ht,rfl⟩,rfl⟩
    exact ⟨projectCurve Γ,⟨Γ,hΓ,rfl⟩,t,ht,rfl⟩

/-- Every physical full trace is exactly a projected ideal full trace. -/
theorem projectFamily_traces (Ξ : Set IdealCurve) :
    traces (projectFamily Ξ) =
      (fun S : Set (ℂ × ℝ) => Prod.fst '' S) '' ((fun Γ : IdealCurve => range Γ) '' Ξ) := by
  ext S
  constructor
  · rintro ⟨γ,⟨Γ,hΓ,rfl⟩,rfl⟩
    exact ⟨range Γ,⟨Γ,hΓ,rfl⟩,(projectCurve_trace Γ).symm⟩
  · rintro ⟨T,⟨Γ,hΓ,rfl⟩,rfl⟩
    exact ⟨projectCurve Γ,⟨Γ,hΓ,rfl⟩,projectCurve_trace Γ⟩

/-- A proper-ended ideal arc is determined by its physical projection. -/
theorem idealArc_eq_of_project_eq {M : Marking} {D E : Set ℂ} {Γ Η : IdealCurve}
    (hΓ : IdealArc M D Γ) (hΗ : IdealArc M E Η)
    (he : projectCurve Γ = projectCurve Η) : Γ = Η := by
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · exact congrArg (fun γ : Curve => γ t) he
  · rw [idealArc_coordinate hΓ,idealArc_coordinate hΗ,he]

theorem NativeWave.projection_injective_on_support {M : Marking} {Ξ : Set IdealCurve}
    (hΞ : NativeWave M Ξ) : InjOn Prod.fst (nativeSupport Ξ) := by
  rintro p hp q hq he
  obtain ⟨Γ,hΓ,t,ht,rfl⟩ := (by
    simpa only [nativeSupport,mem_iUnion,mem_image] using hp)
  obtain ⟨Η,hΗ,s,hs,rfl⟩ := (by
    simpa only [nativeSupport,mem_iUnion,mem_image] using hq)
  apply Prod.ext he
  exact (height_unique_off_slit M ((hΞ.leaf Γ hΓ).inside t ht).2
    ((hΞ.leaf Γ hΓ).on_surface t)).trans
      ((congrArg (height M) he).trans
        (height_unique_off_slit M ((hΞ.leaf Η hΗ).inside s hs).2
          ((hΞ.leaf Η hΗ).on_surface s)).symm)

/-- Arbitrary uncountable Borel native supports project to Borel physical
supports because projection is injective off the slit. -/
theorem NativeWave.project_borel {M : Marking} {Ξ : Set IdealCurve}
    (hΞ : NativeWave M Ξ) : MeasurableSet (MarkedSlitTransport.support (projectFamily Ξ)) := by
  rw [projectFamily_support]
  exact hΞ.borel.image_of_continuousOn_injOn continuous_fst.continuousOn
    hΞ.projection_injective_on_support

/-- Lift every member of the original physical family, retaining all
leaves and using no countable selection. -/
def liftFamily {M : Marking} {Γ : Set Curve} (hΓ : ParentWave M univ Γ) : Set IdealCurve :=
  {Η | ∃ (γ : Curve) (hγ : γ ∈ Γ),
    Η = liftCurve M γ (hΓ.leaf γ hγ).lower (hΓ.leaf γ hγ).upper
      (hΓ.leaf γ hγ).last_end.1 (hΓ.leaf γ hγ).avoids}

@[simp] theorem projectFamily_liftFamily {M : Marking} {Γ : Set Curve}
    (hΓ : ParentWave M univ Γ) : projectFamily (liftFamily hΓ) = Γ := by
  ext γ
  constructor
  · rintro ⟨Η,⟨η,hη,rfl⟩,he⟩
    simpa only [project_liftCurve] using he ▸ hη
  · intro hγ
    exact ⟨_,⟨γ,hγ,rfl⟩,rfl⟩

/-- The full ideal support of the lifted family is the actual graph over
the full original physical support. -/
theorem liftFamily_support {M : Marking} {Γ : Set Curve}
    (hΓ : ParentWave M univ Γ) : nativeSupport (liftFamily hΓ) = graph M '' MarkedSlitTransport.support Γ := by
  have hgraph (γ : Curve) (hγ : γ ∈ Γ) (t : Parameter) (ht : t ∈ parameterInterior) :
      liftCurve M γ (hΓ.leaf γ hγ).lower (hΓ.leaf γ hγ).upper
        (hΓ.leaf γ hγ).last_end.1 (hΓ.leaf γ hγ).avoids t = graph M (γ t) := by
    apply Prod.ext
    · rfl
    · exact height_unique_off_slit M ((hΓ.leaf γ hγ).avoids t ht)
        ((liftCurve_idealArc (hΓ.leaf γ hγ)).on_surface t)
  ext p
  simp only [nativeSupport,MarkedSlitTransport.support,mem_iUnion,mem_image,interiorTrace]
  constructor
  · rintro ⟨Η,⟨γ,hγ,rfl⟩,t,ht,rfl⟩
    exact ⟨γ t,⟨γ,hγ,t,ht,rfl⟩,(hgraph γ hγ t ht).symm⟩
  · rintro ⟨z,⟨γ,hγ,t,ht,rfl⟩,rfl⟩
    exact ⟨_,⟨γ,hγ,rfl⟩,t,ht,hgraph γ hγ t ht⟩

/-- Every physical Borel parent wave gives a full Borel ideal wave
subordinate to the actual left boundary base. -/
theorem liftFamily_nativeWave {M : Marking} {Γ : Set Curve}
    (hΓ : ParentWave M univ Γ) : NativeWave M (liftFamily hΓ) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [liftFamily_support]
    have hs : MarkedSlitTransport.support Γ ⊆ M.slitᶜ := by
      intro z hz
      simp only [MarkedSlitTransport.support,mem_iUnion,interiorTrace,mem_image] at hz
      obtain ⟨γ,hγ,t,ht,rfl⟩ := hz
      exact (hΓ.leaf γ hγ).avoids t ht
    apply hΓ.borel.image_of_continuousOn_injOn ((graph_continuousOn M).mono hs)
    intro z hz w hw he
    exact congrArg Prod.fst he
  · rintro Η ⟨γ,hγ,rfl⟩
    exact liftCurve_idealArc (hΓ.leaf γ hγ)
  · rintro Η ⟨γ,hγ,rfl⟩
    apply everyCollarSubordinate_of_leftClass (liftCurve_idealArc (hΓ.leaf γ hγ))
    simpa only [project_liftCurve] using (hΓ.leaf γ hγ).left_class
  · rintro Η ⟨γ,hγ,rfl⟩ Θ ⟨η,hη,rfl⟩ hne
    have hγη : γ ≠ η := by
      intro he
      subst η
      exact hne rfl
    apply Set.disjoint_left.mpr
    rintro p ⟨s,hs,hsp⟩ ⟨t,ht,htp⟩
    apply (Set.disjoint_left.mp (hΓ.disjoint γ hγ η hη hγη))
      (show p.1 ∈ interiorTrace γ from ⟨s,hs,congrArg Prod.fst hsp⟩)
    exact ⟨t,ht,congrArg Prod.fst htp⟩


/-- Every full native wave projects to the canonical physical parent
wave, with no discarded leaves and with its Borel support preserved. -/
theorem NativeWave.project_parentWave {M : Marking} {Ξ : Set IdealCurve}
    (hΞ : NativeWave M Ξ) : ParentWave M univ (projectFamily Ξ) := by
  refine ⟨hΞ.project_borel,?_,?_⟩
  · rintro γ ⟨Γ,hΓ,rfl⟩
    exact (parentLeaf_iff_everyCollarSubordinate (hΞ.leaf Γ hΓ)).mpr
      (hΞ.subordinate Γ hΓ)
  · rintro γ ⟨Γ,hΓ,rfl⟩ η ⟨Η,hΗ,rfl⟩ hne
    have hΓΗ : Γ ≠ Η := fun he => hne (congrArg projectCurve he)
    apply Set.disjoint_left.mpr
    rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
    have he : (Γ s).1 = (Η t).1 := hsz.trans htz.symm
    have hv : Γ s = Η t := by
      apply Prod.ext he
      exact (height_unique_off_slit M ((hΞ.leaf Γ hΓ).inside s hs).2
        ((hΞ.leaf Γ hΓ).on_surface s)).trans
          ((congrArg (height M) he).trans
            (height_unique_off_slit M ((hΞ.leaf Η hΗ).inside t ht).2
              ((hΞ.leaf Η hΗ).on_surface t)).symm)
    exact (Set.disjoint_left.mp (hΞ.disjoint Γ hΓ Η hΗ hΓΗ))
      (show Γ s ∈ Γ '' parameterInterior from ⟨s,hs,rfl⟩)
      ⟨t,ht,hv.symm⟩

/-- The complete physical parent families are exactly projections of
complete independently specified native waves. -/
theorem parentWave_iff_exists_nativeWave (M : Marking) (Γ : Set Curve) :
    ParentWave M univ Γ ↔ ∃ Ξ : Set IdealCurve,NativeWave M Ξ ∧ projectFamily Ξ = Γ := by
  constructor
  · intro hΓ
    exact ⟨liftFamily hΓ,liftFamily_nativeWave hΓ,projectFamily_liftFamily hΓ⟩
  · rintro ⟨Ξ,hΞ,rfl⟩
    exact hΞ.project_parentWave

/-- Literal physical traces of the ideal paths, measured in the original
complex coordinate rather than by an auxiliary product-space metric. -/
def nativeTraces (Ξ : Set IdealCurve) : Set (Set ℂ) :=
  (fun S : Set (ℂ × ℝ) => Prod.fst '' S) '' ((fun Γ : IdealCurve => range Γ) '' Ξ)

theorem nativeTraces_eq (Ξ : Set IdealCurve) :
    nativeTraces Ξ = traces (projectFamily Ξ) := (projectFamily_traces Ξ).symm

/-- The extremal width of all full Borel waves defined on the actual
ideal completion using the every-collar class. -/
def nativeWidth (M : Marking) : ENNReal :=
  ⨆ Ξ : Set IdealCurve,⨆ (_ : NativeWave M Ξ),SlitWaveModulus.modulus (nativeTraces Ξ)

/-- Exact equality of the two full canonical suprema follows from the
proved bidirectional transport of all leaves, supports, and traces. -/
theorem nativeWidth_eq_parent_width (M : Marking) :
    nativeWidth M = SlitWaveLimit.width M univ := by
  apply le_antisymm
  · apply iSup_le
    intro Ξ
    apply iSup_le
    intro hΞ
    rw [nativeTraces_eq]
    exact SlitWaveLimit.modulus_le_width hΞ.project_parentWave
  · change (⨆ Γ : Set Curve,⨆ (_ : ParentWave M univ Γ),
      SlitWaveModulus.modulus (traces Γ)) ≤ _
    apply iSup_le
    intro Γ
    apply iSup_le
    intro hΓ
    have hw : SlitWaveModulus.modulus (nativeTraces (liftFamily hΓ)) ≤ nativeWidth M :=
      le_iSup_of_le (liftFamily hΓ) (le_iSup_of_le (liftFamily_nativeWave hΓ) le_rfl)
    simpa only [nativeTraces_eq,projectFamily_liftFamily] using hw

end
end ParentWaveNativeWave
