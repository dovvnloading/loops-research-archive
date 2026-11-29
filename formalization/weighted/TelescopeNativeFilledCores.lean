import TelescopeNativeAssembly

/-!
# Filled peripheral sheets and embedded closed Jordan cores

The filled sheet is the old selected relative cover together with a
single copy of the deleted physical carrier. Its topology is the final
topology for the old cover and the peripheral disk chart. This is an
explicit realization of the overlap gluing in #154 §3, not an assumed
embedding or a quotient which identifies unrelated deck sheets.
-/

namespace LoopsTelescopeNativeParts

open Set Function Topology
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeNativeBasin

noncomputable section

def FilledSheet {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (_R : PeripheralReference P H) : Type :=
  P.total ⊕ H

def oldPoint {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) (z : P.total) : FilledSheet R := Sum.inl z

def filledPoint {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) (z : H) : FilledSheet R := Sum.inr z

def sheetChart {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) (z : R.D) : FilledSheet R := by
  classical
  exact if h : (z : ℂ) ∈ H then filledPoint R ⟨z,h⟩
    else oldPoint R (R.sheet ⟨z,z.property,h⟩)

instance filledSheetTopology {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) : TopologicalSpace (FilledSheet R) :=
  TopologicalSpace.coinduced (oldPoint R) P.topology ⊔
    TopologicalSpace.coinduced (sheetChart R) inferInstance

def filledProjection {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) : FilledSheet R → ℂ :=
  fun z => Sum.elim P.physical Subtype.val z

theorem filled_projection_chart {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) (z : R.D) :
    filledProjection R (sheetChart R z) = (z : ℂ) := by
  classical
  by_cases h : (z : ℂ) ∈ H
  · simp [sheetChart,h,filledPoint,filledProjection]
  · simpa [sheetChart,h,oldPoint,filledProjection] using
      R.projects ⟨z,z.property,h⟩

theorem continuous_old_point {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) : Continuous (oldPoint R) := by
  exact continuous_iff_coinduced_le.mpr le_sup_left

theorem continuous_sheet_chart {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) : Continuous (sheetChart R) := by
  exact continuous_iff_coinduced_le.mpr le_sup_right

theorem continuous_filled_projection {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) : Continuous (filledProjection R) := by
  change @Continuous (FilledSheet R) ℂ
    (TopologicalSpace.coinduced (oldPoint R) P.topology ⊔
      TopologicalSpace.coinduced (sheetChart R) inferInstance) _ (filledProjection R)
  refine (continuous_sup_dom (f := filledProjection R)
    (t₁ := TopologicalSpace.coinduced (oldPoint R) P.topology)
    (t₂ := TopologicalSpace.coinduced (sheetChart R) inferInstance)
    (t₃ := inferInstance)).2 ⟨?_, ?_⟩
  · apply (continuous_coinduced_dom (f := oldPoint R) (g := filledProjection R)).2
    exact continuous_subtype_val.comp P.covering.continuous
  · apply (continuous_coinduced_dom (f := sheetChart R) (g := filledProjection R)).2
    have he : filledProjection R ∘ sheetChart R = (fun z : R.D => (z : ℂ)) :=
      funext (filled_projection_chart R)
    rw [he]
    exact continuous_subtype_val

/-- The filled disk chart is a genuine topological embedding. Its
physical projection is the inverse on its image. -/
theorem filled_chart_embedding {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) : IsEmbedding (sheetChart R) := by
  apply IsEmbedding.of_comp (continuous_sheet_chart R) (continuous_filled_projection R)
  have he : filledProjection R ∘ sheetChart R = (fun z : R.D => (z : ℂ)) :=
    funext (filled_projection_chart R)
  rw [he]
  exact IsEmbedding.subtypeVal

def closedChart {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) (A : Set ℂ) (hA : closure A ⊆ R.D) :
    closure A → FilledSheet R :=
  fun z => sheetChart R ⟨z,hA z.property⟩

/-- Compactness is from the closed Jordan chart, not from an interior
hypothesis on the Julia continuum. -/
theorem embedded_closed_chart {B : BasedDomain} {P : SelectedCover B} {H : Set ℂ}
    (R : PeripheralReference P H) (A : Set ℂ) (hA : closure A ⊆ R.D)
    (hcompact : IsCompact (closure A)) :
    IsEmbedding (closedChart R A hA) ∧ IsCompact (range (closedChart R A hA)) := by
  letI : CompactSpace (closure A) := isCompact_iff_compactSpace.mp hcompact
  have he : IsEmbedding (closedChart R A hA) := by
    apply IsEmbedding.of_comp
      ((continuous_sheet_chart R).comp (continuous_subtype_val.subtype_mk _))
      (continuous_filled_projection R)
    have h : filledProjection R ∘ closedChart R A hA =
        (fun z : closure A => (z : ℂ)) := by
      funext z
      exact filled_projection_chart R ⟨z,hA z.property⟩
    change IsEmbedding (filledProjection R ∘ closedChart R A hA)
    rw [h]
    exact IsEmbedding.subtypeVal
  exact ⟨he, isCompact_range he.continuous⟩

def extendFilledMap {B D : BasedDomain} {P : SelectedCover B} {Q : SelectedCover D}
    {H H' : Set ℂ} (R : PeripheralReference P H) (S : PeripheralReference Q H')
    (f : ℂ → ℂ) (L : C(P.total,Q.total)) (hm : MapsTo f H H') :
    FilledSheet R → FilledSheet S :=
  fun z => Sum.elim (fun x => oldPoint S (L x))
    (fun x : H => filledPoint S ⟨f x,hm x.property⟩) z

/-- The glued map is the actual physical map in the filled charts.
The equality on punctured sheets is supplied by lift uniqueness. -/
theorem extended_map_chart {B D : BasedDomain}
    {P : SelectedCover B} {Q : SelectedCover D} {H H' : Set ℂ}
    (R : PeripheralReference P H) (S : PeripheralReference Q H')
    (f : ℂ → ℂ) (L : C(P.total,Q.total)) (hm : MapsTo f H H')
    (hD : MapsTo f R.D S.D) (hpunct : MapsTo f (R.D \ H) (S.D \ H'))
    (hagree : ∀ z : (R.D \ H : Set ℂ),
      L (R.sheet z) = S.sheet ⟨f z,hpunct z.property⟩)
    (z : R.D) :
    extendFilledMap R S f L hm (sheetChart R z) =
      sheetChart S ⟨f z,hD z.property⟩ := by
  classical
  by_cases h : (z : ℂ) ∈ H
  · have hh : f z ∈ H' := hm h
    simp [sheetChart,h,hh,extendFilledMap,filledPoint]
  · have hh : f z ∉ H' := (hpunct ⟨z.property,h⟩).2
    simpa [sheetChart,h,hh,extendFilledMap,oldPoint] using
      congrArg (oldPoint S) (hagree ⟨z,z.property,h⟩)

/-- Continuity of the actual extension across the carrier is a
consequence of the two overlap charts defining the final topology. -/
theorem continuous_extended_map {B D : BasedDomain}
    {P : SelectedCover B} {Q : SelectedCover D} {H H' : Set ℂ}
    (R : PeripheralReference P H) (S : PeripheralReference Q H')
    (f : ℂ → ℂ) (hf : Continuous f) (L : C(P.total,Q.total)) (hm : MapsTo f H H')
    (hD : MapsTo f R.D S.D) (hpunct : MapsTo f (R.D \ H) (S.D \ H'))
    (hagree : ∀ z : (R.D \ H : Set ℂ),
      L (R.sheet z) = S.sheet ⟨f z,hpunct z.property⟩) :
    Continuous (extendFilledMap R S f L hm) := by
  change @Continuous (FilledSheet R) (FilledSheet S)
    (TopologicalSpace.coinduced (oldPoint R) P.topology ⊔
      TopologicalSpace.coinduced (sheetChart R) inferInstance) _
    (extendFilledMap R S f L hm)
  refine (continuous_sup_dom (f := extendFilledMap R S f L hm)
    (t₁ := TopologicalSpace.coinduced (oldPoint R) P.topology)
    (t₂ := TopologicalSpace.coinduced (sheetChart R) inferInstance)
    (t₃ := filledSheetTopology S)).2 ⟨?_, ?_⟩
  · apply (continuous_coinduced_dom (f := oldPoint R) (g := extendFilledMap R S f L hm)).2
    exact (continuous_old_point S).comp L.continuous
  · apply (continuous_coinduced_dom (f := sheetChart R) (g := extendFilledMap R S f L hm)).2
    have he : extendFilledMap R S f L hm ∘ sheetChart R =
        (sheetChart S) ∘ (fun z : R.D => (⟨f z,hD z.property⟩ : S.D)) :=
      funext (extended_map_chart R S f L hm hD hpunct hagree)
    rw [he]
    exact (continuous_sheet_chart S).comp ((hf.comp continuous_subtype_val).subtype_mk _)

/-- The marked telescope now includes compact, embedded closed source
and target charts on the explicitly filled selected sheets. -/
def FilledMappingTelescope {c : ℂ} (C : NativeCycle c) : Prop :=
  ∃ (K : CoverSystem C) (W : PhysicalCollars C K),
    EndpointDegree W ∧
    (∀ j, orbit c (routeTime C.J.clock 0 j.val) W.startCritical ∈ W.A j) ∧
    (∀ j, ∀ p ∈ C.incMarks j,
      W.inc j ((K.source j).liftEnd p.1) = (K.target j).liftEnd p.2) ∧
    (∀ j, ∀ p ∈ C.retMarks j,
      W.ret j ((K.source j).liftEnd p.1) = (K.target (nextStage j)).liftEnd p.2) ∧
    (∀ j, IsEmbedding (closedChart (K.sourceRef j) (W.A j) (W.source_small j)) ∧
      IsCompact (range (closedChart (K.sourceRef j) (W.A j) (W.source_small j)))) ∧
    (∀ j, IsEmbedding (closedChart (K.targetRef j) (W.B j) (W.target_small j)) ∧
      IsCompact (range (closedChart (K.targetRef j) (W.B j) (W.target_small j)))) ∧
    (∀ j, ∃ (hm : MapsTo id (C.H j) (C.H j))
        (hD : MapsTo id (K.sourceRef j).D (K.targetRef j).D),
      Continuous (extendFilledMap (K.sourceRef j) (K.targetRef j) id (W.inc j) hm) ∧
      ∀ z : (K.sourceRef j).D,
        extendFilledMap (K.sourceRef j) (K.targetRef j) id (W.inc j) hm
          (sheetChart (K.sourceRef j) z) =
          sheetChart (K.targetRef j) ⟨z,hD z.property⟩) ∧
    (∀ j, ∃ (hm : MapsTo (C.P j) (C.H j) (C.H (nextStage j)))
        (hD : MapsTo (C.P j) (K.sourceRef j).D (K.targetRef (nextStage j)).D),
      Continuous (extendFilledMap (K.sourceRef j) (K.targetRef (nextStage j))
        (C.P j) (W.ret j) hm) ∧
      ∀ z : (K.sourceRef j).D,
        extendFilledMap (K.sourceRef j) (K.targetRef (nextStage j)) (C.P j) (W.ret j) hm
          (sheetChart (K.sourceRef j) z) =
          sheetChart (K.targetRef (nextStage j)) ⟨C.P j z,hD z.property⟩)

theorem mapping_telescope_filled_decomposition {c : ℂ} (C : NativeCycle c)
    (hFatou : FatouBasinCriticalCycle c)
    (hphysical : WrittenPhysicalConstruction)
    (h1 : NativeS1 C) (h3 : NativeS3 C) (h4 : NativeS4 C) :
    FilledMappingTelescope C := by
  obtain ⟨K,W,hd,hcrit,hi,hret,hia,hra⟩ :=
    mapping_telescope_native_decomposition C hFatou hphysical h1 h3 h4
  refine ⟨K,W,hd,hcrit,hi,hret,?_,?_,?_,?_⟩
  · intro j
    exact embedded_closed_chart (K.sourceRef j) (W.A j) (W.source_small j) (W.jordanA j).2.2.1
  · intro j
    exact embedded_closed_chart (K.targetRef j) (W.B j) (W.target_small j) (W.jordanB j).2.2.1
  · intro j
    have hm : MapsTo id (C.H j) (C.H j) := fun _ hz => hz
    have hD : MapsTo id (K.sourceRef j).D (K.targetRef j).D := by
      intro z hz
      by_cases h : z ∈ C.H j
      · exact (K.targetRef j).inside h
      · exact (K.inc_local j ⟨hz,h⟩).1
    exact ⟨hm,hD,continuous_extended_map (K.sourceRef j) (K.targetRef j)
      id continuous_id (W.inc j) hm hD (K.inc_local j) (hia j),
      extended_map_chart (K.sourceRef j) (K.targetRef j) id (W.inc j)
        hm hD (K.inc_local j) (hia j)⟩
  · intro j
    have hm : MapsTo (C.P j) (C.H j) (C.H (nextStage j)) := by
      intro z hz
      rw [← (h1.1 j).2.2.2.1]
      exact ⟨z,hz,rfl⟩
    have hD : MapsTo (C.P j) (K.sourceRef j).D (K.targetRef (nextStage j)).D := by
      intro z hz
      by_cases h : z ∈ C.H j
      · exact (K.targetRef (nextStage j)).inside (hm h)
      · exact (K.ret_local j ⟨hz,h⟩).1
    exact ⟨hm,hD,continuous_extended_map (K.sourceRef j) (K.targetRef (nextStage j))
      (C.P j) (quadratic_orbit_continuous c (C.J.clock j.val)) (W.ret j)
      hm hD (K.ret_local j) (hra j),
      extended_map_chart (K.sourceRef j) (K.targetRef (nextStage j)) (C.P j) (W.ret j)
        hm hD (K.ret_local j) (hra j)⟩

end
end LoopsTelescopeNativeParts
