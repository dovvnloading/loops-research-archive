import Pin_KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION

open Set Function
namespace StationaryPin

/-- One complete marked access word, retaining both sets and the ordered
representatives at every stage including the central collar. -/
structure AccessWord (X Z : Type*) where
  separator : ℕ → SeparatorRecord X Z
  roots : ℕ → Set (AccessRecord X Z)
  deeps : ℕ → Set (AccessRecord X Z)
  centralIn : AccessRecord X Z
  centralOut : AccessRecord X Z

/-- The actual end-map takes all the marking/provenance data along.
The cyclic order condition in AccessWordValid is on the whole sets. -/
def AccessStep {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (s : ℕ) (E E' : AccessRecord X Z) : Prop :=
  E'.point = C.endMap s E.point ∧
  E'.interval = C.endMap s '' E.interval ∧
  E'.rootSide = E.rootSide ∧ E'.forward = E.forward ∧
  E'.parent = S.physical.F '' E.parent ∧
  E'.sheet = C.ambientF '' E.sheet ∧
  C.survives s E.point E.interval

def AccessWordValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (n : ℕ) (W : AccessWord X Z) : Prop :=
  (∀ s ≤ n,
    SeparatorValid C s (W.separator s) ∧
    (W.roots s).Nonempty ∧ (W.deeps s).Nonempty ∧
    Disjoint (AccessRecord.point '' W.roots s) (AccessRecord.point '' W.deeps s) ∧
    (W.separator s).root ∈ W.roots s ∧ (W.separator s).deep ∈ W.deeps s ∧
    (∀ E ∈ W.roots s, AccessValid C s (W.separator s).U true E) ∧
    (∀ E ∈ W.deeps s, AccessValid C s (W.separator s).U false E)) ∧
  (∀ s, 0 < s → s ≤ n →
    C.conformal (W.separator s).U (W.separator (s-1)).U C.ambientF ∧
    (W.separator s).U ∩ C.ambientF ⁻¹' (D.embed '' S.physical.Q (s-1)) =
      D.embed '' S.physical.Q s ∧
    AccessStep C s (W.separator s).root (W.separator (s-1)).root ∧
    AccessStep C s (W.separator s).deep (W.separator (s-1)).deep ∧
    (∀ E ∈ W.roots s, ∃ E' ∈ W.roots (s-1), AccessStep C s E E') ∧
    (∀ E' ∈ W.roots (s-1), ∃ E ∈ W.roots s, AccessStep C s E E') ∧
    (∀ E ∈ W.deeps s, ∃ E' ∈ W.deeps (s-1), AccessStep C s E E') ∧
    (∀ E' ∈ W.deeps (s-1), ∃ E ∈ W.deeps s, AccessStep C s E E') ∧
    (∀ E₁ ∈ W.roots s ∪ W.deeps s,
      ∀ E₂ ∈ W.roots s ∪ W.deeps s,
      ∀ E₃ ∈ W.roots s ∪ W.deeps s,
      C.cyclicOrder (W.separator s).U E₁.point E₂.point E₃.point ↔
      C.cyclicOrder (W.separator (s-1)).U
        (C.endMap s E₁.point) (C.endMap s E₂.point) (C.endMap s E₃.point))) ∧
  W.centralIn = (W.separator 0).root ∧ W.centralOut = (W.separator 0).deep

end StationaryPin

open StationaryPin
/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_MARKED_ACCESS_ITINERARY.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    ∀ n, S.b ≤ n → n < S.b+2 →
      ∃ W : AccessWord X Z, AccessWordValid C n W

theorem KKL_STATIONARY_MARKED_ACCESS_ITINERARY.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_MARKED_ACCESS_ITINERARY.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    ∀ n, S.b ≤ n → n < S.b+2 →
      ∃ W : AccessWord X Z, AccessWordValid C n W) := Iff.rfl
