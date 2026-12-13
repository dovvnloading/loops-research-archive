import Pin_KKL_STATIONARY_TWO_OCCURRENCE_BINDER

open Set Function StationaryPin

/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_RETAINED_PORTION_REALIZATION.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∃ (u : ℝ) (deep : Z),
      0 < u ∧ u < 1 ∧ D.contactAt (n+1) alpha u deep ∧
      ∀ incoming : Bool, ∃ T : Tower Z,
        TowerValid D (n+1) alpha T ∧
        RouteEnds D (n+1) alpha u deep incoming T

theorem KKL_STATIONARY_RETAINED_PORTION_REALIZATION.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_RETAINED_PORTION_REALIZATION.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∃ (u : ℝ) (deep : Z),
      0 < u ∧ u < 1 ∧ D.contactAt (n+1) alpha u deep ∧
      ∀ incoming : Bool, ∃ T : Tower Z,
        TowerValid D (n+1) alpha T ∧
        RouteEnds D (n+1) alpha u deep incoming T) := Iff.rfl
