import StationaryDepthHSelection
import StationaryDisconnectedRootOnly
import StationaryGeometricFibers
import StationaryPhysicalItinerary

/-! Source-level stationary data interface. X is the physical filled continuum
and V the geometric rational-lamination model, not its marked finite tree.
The names of the actual native objects are parameters. No full-lift, marked
physical incidence, separator, access, or Wave binding is assumed. -/

open Set Function
namespace StationaryPin

/-- The canonical data of Lemmas 2.1–2.2 and the imported native carrier.
The component certificate is the one used by central_parent_induction in
StationaryProperParentSelection. -/
structure Chain (X : Type*) [TopologicalSpace X] (b P : ℕ) where
  F : X → X
  T : Set X
  D : Set X
  K : Fin P → Set X
  Q : ℕ → Set X
  L : ℕ → Set X
  Omega : ℕ → Set X
  alpha : ℕ → X
  mark : ℕ → X
  critical : X
  criticalIndex : Fin P
  continuousF : Continuous F
  compactT : IsCompact T
  connectedT : IsConnected T
  cycleCompact : ∀ i, IsCompact (K i)
  cycleConnected : ∀ i, IsConnected (K i)
  cycleDisjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  cycleInT : ∀ i, K i ⊆ T
  cycleNext : ∀ i j : Fin P, j.val = (i.val+1) % P → F '' K i = K j
  leastT : ∀ B : Set X, IsCompact B → IsConnected B →
    (∀ i, K i ⊆ B) → T ⊆ B
  forwardT : MapsTo F T T
  criticalIndexZero : criticalIndex.val = 0
  criticalIn : critical ∈ K criticalIndex
  Qzero : Q 0 = K criticalIndex
  fixedAlpha : F (alpha 0) = alpha 0
  Dcomponent : D = connectedComponentIn ({alpha 0} : Set X)ᶜ critical
  openF : IsOpenMap F
  openD : IsOpen D
  Dcovered : D ⊆ F '' D
  criticalLimbInj : InjOn F (D ∩ F ⁻¹' D)
  Lzero : L 0 = T ∩ D
  Linside : ∀ j ≤ b+2, L j ⊆ D
  Qinside : ∀ j ≤ b+2, Q j ⊆ L j
  markIn : ∀ j ≤ b+2, mark j ∈ Q j
  Qparent : ∀ j < b+2, F '' Q (j+1) = Q j
  Qhomeomorph : ∀ j < b+2, ∃ e : Q (j+1) ≃ₜ Q j,
    ∀ z, (e z : X) = F z
  Qcomponent : ∀ j < b+2, Q (j+1) =
    connectedComponentIn (F ⁻¹' Q j) (mark (j+1))
  Lparent : ∀ j < b+2, L (j+1) =
    connectedComponentIn (F ⁻¹' L j) (mark (j+1))
  Lmaps : ∀ j < b+2, MapsTo F (L (j+1)) (L j)
  alphaParent : ∀ j < b+2, F (alpha (j+1)) = alpha j
  omegaZero : Omega 0 = D
  omegaStep : ∀ j < b+2, Omega (j+1) = D ∩ F ⁻¹' Omega j
  omegaComponent : ∀ j, 0 < j → j ≤ b+2 →
    Omega j = connectedComponentIn ({alpha j} : Set X)ᶜ (mark j)
  omegaClosure : ∀ j, 0 < j → j ≤ b+2 →
    closure (Omega j) = Omega j ∪ {alpha j}

/-- Ordered whole-component address; the j-th entry is the actual set. -/
def Chain.address {X : Type*} [TopologicalSpace X] {b P : ℕ}
    (C : Chain X b P) (n : ℕ) : Fin n → Set X :=
  fun j => C.L (j.val+1)

/-- The shared physical/model setting. The map is the supplied native
natural projection; the open optional full identification package is not
a field. Its native identity is a source-level input, not a theorem here. -/
structure Setting (X V : Type*) [TopologicalSpace X] [TopologicalSpace V] where
  b : ℕ
  q : ℕ
  P : ℕ
  rotationDenominator : 2 ≤ q
  highType : b < q
  periodBound : q ≤ P
  physical : Chain X b P
  model : Chain V b P
  limbs : ℕ → Set X
  limbZero : limbs 0 = physical.D
  limbNonempty : ∀ j < q, (limbs j).Nonempty
  limbDisjoint : ∀ j k, j < q → k < q → j ≠ k → Disjoint (limbs j) (limbs k)
  limbPartition : (⋃ j < q, limbs j) = ({physical.alpha 0} : Set X)ᶜ
  criticalValueLimb : physical.F physical.critical ∈ limbs 1
  criticalLimbImage : physical.F '' (limbs 0) = (Set.univ : Set X)
  noncriticalLimbMap : ∀ j, 0 < j → j < q →
    ∃ e : limbs j ≃ₜ limbs ((j+1) % q), ∀ z, (e z : X) = physical.F z
  criticalFiber : physical.F ⁻¹' ({physical.F physical.critical} : Set X) = {physical.critical}
  regularFiber : ∀ x : X, x ≠ physical.F physical.critical →
    ∃ y z : X, y ≠ z ∧ physical.F ⁻¹' ({x} : Set X) = {y,z}
  limbBound : ∀ j < q, ∃ I : Finset (Fin P), I.card ≤ b ∧
    ∀ i, physical.K i ⊆ limbs j → i ∈ I
  modelLocallyConnected : LocallyConnectedSpace V
  pi : X → V
  piContinuous : Continuous pi
  piSurjective : Surjective pi
  piSemiconj : Semiconj pi physical.F model.F
  modelIncidence : ∀ n ≤ b+2, (model.L n ∩ model.T).Nonempty →
    ∃ i : Fin P, model.K i ⊆ model.L n

end StationaryPin

/-- Statement only; the theorem below records its literal unfolding. -/
def KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT.Statement {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] : Prop :=
  ∀ S : StationaryPin.Setting X V, ¬ LocallyConnectedSpace X →
    (∀ n ≤ S.b+2, S.pi ⁻¹' S.model.L n = S.physical.L n) ∧
    (∀ i : Fin S.P, S.pi '' S.physical.K i ⊆ S.model.K i) ∧
    (∀ n ≤ S.b+2, ∀ i : Fin S.P,
      S.model.K i ⊆ S.model.L n → S.physical.K i ⊆ S.physical.L n)

theorem KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT.statement_def {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] :
    KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT.Statement (X := X) (V := V) ↔
  (∀ S : StationaryPin.Setting X V, ¬ LocallyConnectedSpace X →
    (∀ n ≤ S.b+2, S.pi ⁻¹' S.model.L n = S.physical.L n) ∧
    (∀ i : Fin S.P, S.pi '' S.physical.K i ⊆ S.model.K i) ∧
    (∀ n ≤ S.b+2, ∀ i : Fin S.P,
      S.model.K i ⊆ S.model.L n → S.physical.K i ⊆ S.physical.L n)) := Iff.rfl
