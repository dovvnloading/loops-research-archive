import TelescopeNativeBasin
import Mathlib.Topology.Homotopy.Lifting

/-!
# Physical stage data and the three remaining interfaces

All planar sets are subsets of the actual complex dynamical plane. Marked
points are based paths in specified complement domains, not arbitrary
labels. No Jordan telescope or global lifted stage map is a field of the
input cycle. The phase test is a test on individual prescribed path pairs.
-/

namespace LoopsTelescopeNativeParts

open Set Function unitInterval
open QuadraticEscape LoopsStationaryFiberDynamics
open LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsQuadraticCylinderCensus LoopsTelescopeRamification
open LoopsTelescopeNativeBasin
open scoped BigOperators

noncomputable section

structure BasedDomain where
  domain : Set ℂ
  point : domain
  subgroup : Subgroup (FundamentalGroup domain point)

structure BasedPath (B : BasedDomain) where
  endpoint : B.domain
  path : Path B.point endpoint

structure SelectedCover (B : BasedDomain) where
  total : Type
  topology : TopologicalSpace total
  projection : total → B.domain
  covering : @IsCoveringMap total B.domain topology _ projection
  point : total
  point_eq : projection point = B.point
  connected : @IsConnected total topology univ
  subgroup_eq :
    (FundamentalGroup.mapOfEq
      (@ContinuousMap.mk total B.domain topology _ projection covering.continuous)
      point_eq).range = B.subgroup

attribute [instance] SelectedCover.topology

def SelectedCover.physical {B : BasedDomain} (P : SelectedCover B)
    (z : P.total) : ℂ := (P.projection z : ℂ)

def SelectedCover.liftEnd {B : BasedDomain} (P : SelectedCover B)
    (a : BasedPath B) : P.total :=
  P.covering.liftPath a.path.toContinuousMap P.point
    (a.path.source.trans P.point_eq.symm) 1

/-- Path-level comparison of the prescribed sheets. The two paths are
actual covering-space paths. No global lift, embedded core or degree-two
return is postulated by this test. -/
def PhaseTest {B D : BasedDomain} (P : SelectedCover B) (Q : SelectedCover D)
    (f : ℂ → ℂ) (connector : BasedPath D)
    (a : BasedPath B) (b : BasedPath D) : Prop :=
  ∃ γ : Path P.point (P.liftEnd a),
    (∀ t, P.projection (γ t) = a.path t) ∧
    ∃ η : Path (Q.liftEnd connector) (Q.liftEnd b),
      ∀ t, Q.physical (η t) = f (P.physical (γ t))

theorem phase_test_preserved {B D : BasedDomain}
    (P : SelectedCover B) (Q : SelectedCover D) (f : ℂ → ℂ)
    (connector : BasedPath D) (a : BasedPath B) (b : BasedPath D)
    (L : C(P.total, Q.total)) (hbase : L P.point = Q.liftEnd connector)
    (hmap : ∀ z, Q.physical (L z) = f (P.physical z))
    (hphase : PhaseTest P Q f connector a b) :
    L (P.liftEnd a) = Q.liftEnd b := by
  obtain ⟨γ, _, η, hη⟩ := hphase
  have he : Q.projection ∘ (L ∘ γ) = Q.projection ∘ η := by
    funext t
    apply Subtype.ext
    exact (hmap (γ t)).trans (hη t).symm
  have h0 : (L ∘ γ) 0 = η 0 := by
    simpa only [Function.comp_apply, Path.source] using hbase
  have hu := Q.covering.eq_of_comp_eq (L.continuous.comp γ.continuous)
    η.continuous he 0 h0
  simpa only [Function.comp_apply, Path.target] using congrFun hu 1

def nextStage {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def JordanDisk (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsPreconnected D ∧ IsCompact (closure D) ∧
    ∃ h : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure D,
      ∀ z, (h z : ℂ) ∈ D ↔ (z : ℂ) ∈ Metric.ball (0 : ℂ) 1

/-- A finite native record retains the actual stage clocks, the exact
marked complement domains and the full set of prescribed path pairs.
The underlying Julia-carrier data carry the source critical mark. -/
structure NativeCycle (c : ℂ) where
  J : JuliaCycle c
  anchor : Fin J.length → ℂ
  degree : Fin J.length → ℕ
  excluded : Fin J.length → Set ℂ
  authorized : Fin J.length → Set ℂ
  src : Fin J.length → BasedDomain
  dst : Fin J.length → BasedDomain
  incConnector : ∀ j, BasedPath (dst j)
  retConnector : ∀ j, BasedPath (dst (nextStage j))
  incMarks : ∀ j, Set (BasedPath (src j) × BasedPath (dst j))
  retMarks : ∀ j, Set (BasedPath (src j) × BasedPath (dst (nextStage j)))

def NativeCycle.H {c : ℂ} (C : NativeCycle c) (j : Fin C.J.length) :=
  C.J.carrier j.val

def NativeCycle.P {c : ℂ} (C : NativeCycle c) (j : Fin C.J.length) :=
  orbit c (C.J.clock j.val)

def NativeCycle.first {c : ℂ} (C : NativeCycle c) : Fin C.J.length :=
  ⟨0, C.J.positive⟩

def NativeCycle.time {c : ℂ} (C : NativeCycle c) :=
  routeTime C.J.clock 0 C.J.length

/-- S1: actual cyclic inverse components with their exact multiplicities. -/
def NativeS1 {c : ℂ} (C : NativeCycle c) : Prop :=
  (∀ j, IsConnected (C.H j)ᶜ ∧ C.anchor j ∈ C.H j ∧
    C.H j = connectedComponentIn (C.P j ⁻¹' C.H (nextStage j)) (C.anchor j) ∧
    C.P j '' C.H j = C.H (nextStage j) ∧
    ∀ y ∈ C.H (nextStage j),
      (∑ z ∈ localFiber c (C.J.clock j.val) (C.H j) y,
        analyticOrderNatAt (fun w => C.P j w - y) z) = C.degree j) ∧
  ∃ a : Fin C.J.length, C.degree a = 2 ∧ ∀ j, j ≠ a → C.degree j = 1

/-- S3: closed marked complements and authorized localization. Infinity
is omitted from every plane domain and is fixed by the polynomial. -/
def NativeS3 {c : ℂ} (C : NativeCycle c) : Prop :=
  ∀ j, IsClosed (C.excluded j) ∧ Disjoint (C.H j) (C.excluded j) ∧
    IsOpen (C.authorized j) ∧ C.H j ⊆ C.authorized j ∧
    MapsTo (C.P j) (C.H j ∪ C.excluded j)
      (C.H (nextStage j) ∪ C.excluded (nextStage j)) ∧
    (∀ z, deriv (C.P j) z = 0 →
      C.P j z ∈ C.H (nextStage j) ∪ C.excluded (nextStage j)) ∧
    (C.dst j).domain =
      connectedComponentIn (C.H j ∪ C.excluded j)ᶜ ((C.dst j).point : ℂ) ∧
    (C.src j).domain =
      connectedComponentIn (C.P j ⁻¹' (C.dst (nextStage j)).domain)
        ((C.src j).point : ℂ) ∧
    ((C.incConnector j).endpoint : ℂ) = ((C.src j).point : ℂ) ∧
    ((C.retConnector j).endpoint : ℂ) = C.P j ((C.src j).point : ℂ)

/-- The specified subgroup is the actual image of the peripheral
annulus group in the complement group, at the declared basepoint.
This uses an individual collar, not a cyclic system of nested cores. -/
def Peripheral (B : BasedDomain) (H : Set ℂ) : Prop :=
  ∃ D : Set ℂ, JordanDisk D ∧ H ⊆ D ∧
    ∃ i : C((D \ H : Set ℂ), B.domain),
      (∀ z, (i z : ℂ) = (z : ℂ)) ∧
      ∃ x : (D \ H : Set ℂ), ∃ h : i x = B.point,
        (FundamentalGroup.mapOfEq i h).range = B.subgroup

/-- A one-sheeted peripheral reference chart, before the cyclic collar
construction. Its basepoint is the specified point of the cover. -/
structure PeripheralReference {B : BasedDomain} (P : SelectedCover B)
    (H : Set ℂ) where
  D : Set ℂ
  jordan : JordanDisk D
  inside : H ⊆ D
  connected : IsConnected (D \ H)
  section : C((D \ H : Set ℂ), P.total)
  projects : ∀ z, P.physical (section z) = (z : ℂ)
  base : (D \ H : Set ℂ)
  base_eq : (base : ℂ) = P.physical P.point
  base_lift : section base = P.point

structure CoverSystem {c : ℂ} (C : NativeCycle c) where
  source : ∀ j, SelectedCover (C.src j)
  target : ∀ j, SelectedCover (C.dst j)
  source_peripheral : ∀ j, Peripheral (C.src j) (C.H j)
  target_peripheral : ∀ j, Peripheral (C.dst j) (C.H j)
  sourceRef : ∀ j, PeripheralReference (source j) (C.H j)
  targetRef : ∀ j, PeripheralReference (target j) (C.H j)
  inc_local : ∀ j, (sourceRef j).D \ C.H j ⊆ (targetRef j).D \ C.H j
  ret_local : ∀ j, MapsTo (C.P j) ((sourceRef j).D \ C.H j)
    ((targetRef (nextStage j)).D \ C.H (nextStage j))
  inc_base : ∀ j, (targetRef j).section
    ⟨(sourceRef j).base, inc_local j (sourceRef j).base.property⟩ =
      (target j).liftEnd (C.incConnector j)
  ret_base : ∀ j, (targetRef (nextStage j)).section
    ⟨C.P j (sourceRef j).base, ret_local j (sourceRef j).base.property⟩ =
      (target (nextStage j)).liftEnd (C.retConnector j)

/-- S4: peripheral covers with the actual prescribed phase comparisons.
The comparisons are at the marked path level, before choosing any
compatible embedded Jordan cores or global lifted maps. -/
def NativeS4 {c : ℂ} (C : NativeCycle c) : Prop :=
  ∃ K : CoverSystem C, ∀ j,
    (∀ p ∈ C.incMarks j, PhaseTest (K.source j) (K.target j) id
      (C.incConnector j) p.1 p.2) ∧
    (∀ p ∈ C.retMarks j, PhaseTest (K.source j) (K.target (nextStage j))
      (C.P j) (C.retConnector j) p.1 p.2)

/-- The basin part needs no additional geometry, no compact-containment
of a carrier in its own interior, and no selected-cover assumption. -/
theorem native_cycle_s2 {c : ℂ} (C : NativeCycle c)
    (hFatou : FatouBasinCriticalCycle c) : NativeS2 C.J :=
  native_s2 C.J hFatou

end
end LoopsTelescopeNativeParts
