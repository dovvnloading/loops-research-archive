import TelescopeNativeParts

/-!
# Assembly on the actual native records

The unmarked geometric construction of the merged written theorem #154
and the ledger's planar compiler are explicitly separated from the
kernel-checked consequences. The phase equations and the analytic
degree of the physical endpoint are proved here; the source-facing
saturation, closed marking and peripheral data remain distinct tasks.
-/

namespace LoopsTelescopeNativeParts

open Set Function
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsQuadraticCylinderCensus LoopsTelescopeRamification
open LoopsTelescopeNativeBasin
open scoped BigOperators

noncomputable section

/-- The actual unmarked outputs of the cyclic collar construction and
the selected planar compiler: bounded Jordan charts, the relative-cover
maps, and a factorization of the physical endpoint at its critical
encounter. The prescribed mark pairs do not occur in these fields. -/
structure PhysicalCollars {c : ℂ} (C : NativeCycle c) (K : CoverSystem C) where
  A : Fin C.J.length → Set ℂ
  B : Fin C.J.length → Set ℂ
  jordanA : ∀ j, JordanDisk (A j)
  jordanB : ∀ j, JordanDisk (B j)
  carrier_inside : ∀ j, C.H j ⊆ A j
  compact_inside : ∀ j, closure (A j) ⊆ B j
  authorized : ∀ j, closure (B j) ⊆ C.authorized j
  obstacles : ∀ j, Disjoint (closure (B j)) (C.excluded j)
  component : ∀ j, A j =
    connectedComponentIn (C.P j ⁻¹' B (nextStage j)) (C.anchor j)
  core_exact : ∀ j, A j ∩ C.P j ⁻¹' C.H (nextStage j) = C.H j
  onto : ∀ j, C.P j '' A j = B (nextStage j)
  stage_degree : ∀ j, ∀ y ∈ B (nextStage j),
    (∑ z ∈ localFiber c (C.J.clock j.val) (A j) y,
      analyticOrderNatAt (fun w => C.P j w - y) z) = C.degree j
  inc : ∀ j, C((K.source j).total, (K.target j).total)
  ret : ∀ j, C((K.source j).total, (K.target (nextStage j)).total)
  inc_base : ∀ j, inc j (K.source j).point =
    (K.target j).liftEnd (C.incConnector j)
  ret_base : ∀ j, ret j (K.source j).point =
    (K.target (nextStage j)).liftEnd (C.retConnector j)
  inc_proj : ∀ j z, (K.target j).physical (inc j z) = (K.source j).physical z
  ret_proj : ∀ j z, (K.target (nextStage j)).physical (ret j z) =
    C.P j ((K.source j).physical z)
  source_small : ∀ j, closure (A j) ⊆ (K.sourceRef j).D
  target_small : ∀ j, closure (B j) ⊆ (K.targetRef j).D
  U : Set ℂ
  jordanU : JordanDisk U
  compactU : closure U ⊆ B C.first
  startCritical : ℂ
  critical_inside : startCritical ∈ C.H C.first
  a : ℕ
  b : ℕ
  clock_eq : C.time = a + 1 + b
  critical_eq : orbit c a startCritical = 0
  critical_target : orbit c b c ∈ B C.first
  middle : Set ℂ
  suffix : Set ℂ
  suffix_component : suffix =
    connectedComponentIn (orbit c b ⁻¹' B C.first) c
  middle_component : middle =
    connectedComponentIn ((fun w : ℂ => w^2+c) ⁻¹' suffix) 0
  prefix_component : U =
    connectedComponentIn (orbit c a ⁻¹' middle) startCritical
  prefix_injective : InjOn (orbit c a) U
  suffix_injective : InjOn (orbit c b) suffix
  full_route : ∀ z ∈ U, ∀ j, orbit c (routeTime C.J.clock 0 j.val) z ∈ A j
  critical_route : ∀ j, orbit c (routeTime C.J.clock 0 j.val) startCritical ∈ C.H j

/-- The precise external interface used from #154, Lemmas 2.1–2.2 and
§§3–4, the planar compiler and QL_RETURN_FACTORIZATION. It is a named
proof parameter for previously proved written results, not a new Lean
foundational declaration. No prescribed native path-pair compatibility
or endpoint weighted-degree equation is part of the output. -/
def WrittenPhysicalConstruction : Prop :=
  ∀ (c : ℂ) (C : NativeCycle c) (K : CoverSystem C),
    NativeS1 C → NativeS2 C.J → NativeS3 C → Nonempty (PhysicalCollars C K)

/-- Based lift uniqueness on the connected reference annulus gives
agreement with the prescribed reference sheet at every point, not
just at the basepoint. -/
theorem reference_lift_agrees {B D : BasedDomain}
    (P : SelectedCover B) (Q : SelectedCover D) (H H' : Set ℂ)
    (R : PeripheralReference P H) (S : PeripheralReference Q H')
    (f : ℂ → ℂ) (hf : Continuous f) (hm : MapsTo f (R.D \ H) (S.D \ H'))
    (L : C(P.total, Q.total))
    (hl : ∀ z, Q.physical (L z) = f (P.physical z))
    (hb : L P.point = S.section ⟨f R.base, hm R.base.property⟩) :
    ∀ z : (R.D \ H : Set ℂ), L (R.section z) = S.section ⟨f z, hm z.property⟩ := by
  letI : PreconnectedSpace (R.D \ H : Set ℂ) :=
    isPreconnected_iff_preconnectedSpace.mp R.connected.isPreconnected
  let g : (R.D \ H : Set ℂ) → (S.D \ H' : Set ℂ) :=
    fun z => ⟨f z, hm z.property⟩
  have hg : Continuous g :=
    (hf.comp continuous_subtype_val).subtype_mk _
  have hproj : Q.projection ∘ (L ∘ R.section) = Q.projection ∘ (S.section ∘ g) := by
    funext z
    apply Subtype.ext
    change Q.physical (L (R.section z)) = Q.physical (S.section (g z))
    rw [hl, R.projects, S.projects]
    rfl
  have hbase : (L ∘ R.section) R.base = (S.section ∘ g) R.base := by
    change L (R.section R.base) = S.section (g R.base)
    rw [R.base_lift]
    exact hb
  have he := Q.covering.eq_of_comp_eq (L.continuous.comp R.section.continuous)
    (S.section.continuous.comp hg) hproj R.base hbase
  intro z
  exact congrFun he z

/-- Analytic degree and compact preimages of the whole closed return,
obtained by the archived one-critical saturated-component theorem. -/
def EndpointDegree {c : ℂ} {C : NativeCycle c} {K : CoverSystem C}
    (W : PhysicalCollars C K) : Prop :=
  W.U = connectedComponentIn (orbit c C.time ⁻¹' W.B C.first) W.startCritical ∧
  orbit c C.time '' W.U = W.B C.first ∧
  (∀ T : Set ℂ, IsCompact T → T ⊆ W.B C.first →
    IsCompact (W.U ∩ orbit c C.time ⁻¹' T)) ∧
  ∀ v ∈ W.B C.first,
    (∑ z ∈ localFiber c C.time W.U v,
      analyticOrderNatAt (fun w => orbit c C.time w - v) z) = 2

theorem physical_endpoint_degree {c : ℂ} {C : NativeCycle c}
    {K : CoverSystem C} (W : PhysicalCollars C K) : EndpointDegree W := by
  unfold EndpointDegree
  rw [W.clock_eq]
  exact selected_saturated_return_full_degree c W.a W.b W.U W.middle W.suffix
    (W.B C.first) W.startCritical W.critical_eq (W.jordanB C.first).1
    (W.jordanB C.first).2.1 W.critical_target W.suffix_component
    W.middle_component W.prefix_component W.prefix_injective W.suffix_injective

/-- Output of the native decomposition. The charts and maps are the
actual selected cover system, all original path pairs are preserved,
the inclusion agrees with the physical identity on the reference
annuli (hence on the closure collars), and the covering map agrees
with the actual polynomial on those annuli. -/
def MappingTelescope {c : ℂ} (C : NativeCycle c) : Prop :=
  ∃ (K : CoverSystem C) (W : PhysicalCollars C K),
    EndpointDegree W ∧
    (∀ j, ∀ p ∈ C.incMarks j,
      W.inc j ((K.source j).liftEnd p.1) = (K.target j).liftEnd p.2) ∧
    (∀ j, ∀ p ∈ C.retMarks j,
      W.ret j ((K.source j).liftEnd p.1) = (K.target (nextStage j)).liftEnd p.2) ∧
    (∀ j, ∀ z : ((K.sourceRef j).D \ C.H j : Set ℂ),
      W.inc j ((K.sourceRef j).section z) =
        (K.targetRef j).section ⟨z, K.inc_local j z.property⟩) ∧
    (∀ j, ∀ z : ((K.sourceRef j).D \ C.H j : Set ℂ),
      W.ret j ((K.sourceRef j).section z) =
        (K.targetRef (nextStage j)).section
          ⟨C.P j z, K.ret_local j z.property⟩)

/-- S1–S4 suffice for the native result, with the precise previously
proved written geometric construction supplied as a theorem parameter.
The marked phase and analytic multiplicity conclusions are proved,
not supplied by that parameter. -/
theorem mapping_telescope_of_four {c : ℂ} (C : NativeCycle c)
    (hphysical : WrittenPhysicalConstruction)
    (h1 : NativeS1 C) (h2 : NativeS2 C.J) (h3 : NativeS3 C)
    (h4 : NativeS4 C) : MappingTelescope C := by
  obtain ⟨K, hK⟩ := h4
  obtain ⟨W⟩ := hphysical c C K h1 h2 h3
  refine ⟨K, W, physical_endpoint_degree W, ?_, ?_, ?_, ?_⟩
  · intro j p hp
    exact phase_test_preserved (K.source j) (K.target j) id
      (C.incConnector j) p.1 p.2 (W.inc j) (W.inc_base j)
      (W.inc_proj j) ((hK j).1 p hp)
  · intro j p hp
    exact phase_test_preserved (K.source j) (K.target (nextStage j)) (C.P j)
      (C.retConnector j) p.1 p.2 (W.ret j) (W.ret_base j)
      (W.ret_proj j) ((hK j).2 p hp)
  · intro j z
    exact reference_lift_agrees (K.source j) (K.target j) (C.H j) (C.H j)
      (K.sourceRef j) (K.targetRef j) id continuous_id (K.inc_local j)
      (W.inc j) (W.inc_proj j) ((W.inc_base j).trans (K.inc_base j).symm) z
  · intro j z
    exact reference_lift_agrees (K.source j) (K.target (nextStage j)) (C.H j)
      (C.H (nextStage j)) (K.sourceRef j) (K.targetRef (nextStage j)) (C.P j)
      (quadratic_orbit_continuous c (C.J.clock j.val)) (K.ret_local j)
      (W.ret j) (W.ret_proj j) ((W.ret_base j).trans (K.ret_base j).symm) z

/-- The remaining parts are exactly the separately stated physical
saturation, closed marking, and peripheral/phase interfaces. S2 is
discharged without any of those hypotheses. -/
theorem mapping_telescope_native_decomposition {c : ℂ} (C : NativeCycle c)
    (hFatou : FatouBasinCriticalCycle c)
    (hphysical : WrittenPhysicalConstruction)
    (h1 : NativeS1 C) (h3 : NativeS3 C) (h4 : NativeS4 C) :
    MappingTelescope C :=
  mapping_telescope_of_four C hphysical h1 (native_cycle_s2 C hFatou) h3 h4

end
end LoopsTelescopeNativeParts
