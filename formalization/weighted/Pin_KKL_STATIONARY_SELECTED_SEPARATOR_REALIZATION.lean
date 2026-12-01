import Pin_KKL_STATIONARY_INCOMING_WINDOW_ANCHOR
import StationarySeparatorTransport
import StationaryMultiInterface

open Set Function
namespace StationaryPin

/-- Native full carrier and primitive collar/prime-end data. None of the
relations asserts that a selected proof-used collar or access exists.
The actual KKL prime-end compactifications, marking and pulled carrier
must be supplied, not replaced by finite tree labels. -/
structure CollarData {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [MetricSpace Z] {S : Setting X V} (D : OccurrenceData S Z) where
  fullCarrier : ℕ → Set X
  ambientF : Z → Z
  extendsF : ∀ x, ambientF (D.embed x) = D.embed (S.physical.F x)
  jordan : Set Z → Prop
  primeEnds : Set Z → Set Z
  markedIntervals : ℕ → Set (Set Z)
  approaches : ℕ → Set Z → Z → Set X → Prop
  proofUsed : ℕ → Set Z → Prop
  cyclicOrder : Set Z → Z → Z → Z → Prop
  conformal : Set Z → Set Z → (Z → Z) → Prop
  endMap : ℕ → Z → Z
  survives : ℕ → Z → Set Z → Prop

/-- Full carrier, not merely the intersection with the selected inverse
sheet. Membership of both sides and omission of Q are explicit. The
component formulation matches StationarySeparatorTransport. -/
def FullSeparator {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (s : ℕ) : Prop :=
  let A := C.fullCarrier s \ S.physical.Q s
  S.physical.Q s ⊆ C.fullCarrier s ∧
  S.physical.alpha s ∈ A ∧
  S.physical.L (s+1) ⊆ A ∧
  Disjoint (S.physical.L (s+1)) (connectedComponentIn A (S.physical.alpha s))

/-- Access records have actual prime-end points, marking intervals and
whole parent and sheet data, not abstract vertices. -/
structure AccessRecord (X Z : Type*) where
  point : Z
  interval : Set Z
  parent : Set X
  sheet : Set Z
  rootSide : Bool
  forward : Bool

/-- The two routes are defined by the full punctured carrier. -/
def AccessValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (s : ℕ) (U : Set Z) (root : Bool)
    (E : AccessRecord X Z) : Prop :=
  let A := C.fullCarrier s \ S.physical.Q s
  E.rootSide = root ∧ E.point ∈ C.primeEnds U ∧
  E.interval ∈ C.markedIntervals s ∧ E.point ∈ E.interval ∧
  D.sheetOf s (D.embed '' E.parent) E.sheet ∧
  (if root then E.parent = connectedComponentIn A (S.physical.alpha s)
   else ∃ x ∈ S.physical.L (s+1),
     E.parent = connectedComponentIn A x ∧ S.physical.L (s+1) ⊆ E.parent) ∧
  C.approaches s U E.point E.parent

structure SeparatorRecord (X Z : Type*) where
  U : Set Z
  root : AccessRecord X Z
  deep : AccessRecord X Z

def SeparatorValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (s : ℕ) (R : SeparatorRecord X Z) : Prop :=
  FullSeparator C s ∧ C.jordan R.U ∧ IsOpen R.U ∧
  D.embed '' S.physical.Q s ⊆ R.U ∧ C.proofUsed s R.U ∧
  AccessValid C s R.U true R.root ∧ AccessValid C s R.U false R.deep

end StationaryPin

open StationaryPin
/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    (∃ R : SeparatorRecord X Z, SeparatorValid C 0 R) ∧
    (∀ s, 0 < s → s < S.b+2 →
      ∃ R : SeparatorRecord X Z, SeparatorValid C s R)

theorem KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    (∃ R : SeparatorRecord X Z, SeparatorValid C 0 R) ∧
    (∀ s, 0 < s → s < S.b+2 →
      ∃ R : SeparatorRecord X Z, SeparatorValid C s R)) := Iff.rfl
