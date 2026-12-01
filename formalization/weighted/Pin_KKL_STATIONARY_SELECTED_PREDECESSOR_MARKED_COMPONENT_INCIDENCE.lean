import Pin_KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT

open Set

/-- Statement only; the theorem below records its literal unfolding. -/
def KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.Statement {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] : Prop :=
  ∀ S : StationaryPin.Setting X V,
    (S.physical.L S.b ∩ S.physical.T).Nonempty →
      ∃ i : Fin S.P, (S.physical.K i ∩ S.physical.L S.b).Nonempty

theorem KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.statement_def {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] :
    KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.Statement (X := X) (V := V) ↔
  (∀ S : StationaryPin.Setting X V,
    (S.physical.L S.b ∩ S.physical.T).Nonempty →
      ∃ i : Fin S.P, (S.physical.K i ∩ S.physical.L S.b).Nonempty) := Iff.rfl
