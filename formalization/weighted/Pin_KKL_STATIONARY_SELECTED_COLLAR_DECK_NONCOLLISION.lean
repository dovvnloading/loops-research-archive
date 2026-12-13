import Pin_KKL_STATIONARY_SELECTED_CORRIDOR_CONFINEMENT

open Set Function
namespace StationaryPin

/-- Equality of geometric paths, allowing all homeomorphic changes of
parameter, in particular reversal. This is not endpoint-pair equality. -/
def GeometricPathEq {Z : Type*} (p q : OpenPath Z) : Prop :=
  ∃ e : UnitOpen ≃ₜ UnitOpen, ∀ t, p t = q (e t)

end StationaryPin

open StationaryPin
/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_SELECTED_COLLAR_DECK_NONCOLLISION.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∀ (u : ℝ) (deep : Z) (minus plus : Tower Z),
      BoundPair D (n+1) alpha u deep minus plus →
    ∀ (W : AccessWord X Z) (G : CollarGeometry Z),
      AccessWordValid C n W → GeometryValid C n W G →
    ∀ Rminus Rplus : CorridorCut Z,
      CorridorValid C n G minus Rminus →
      CorridorValid C n G plus Rplus →
      range Rminus.lifted ≠ range Rplus.lifted →
      ¬ GeometricPathEq Rplus.lambda (G.tau ∘ Rminus.lambda)

theorem KKL_STATIONARY_SELECTED_COLLAR_DECK_NONCOLLISION.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_SELECTED_COLLAR_DECK_NONCOLLISION.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∀ (u : ℝ) (deep : Z) (minus plus : Tower Z),
      BoundPair D (n+1) alpha u deep minus plus →
    ∀ (W : AccessWord X Z) (G : CollarGeometry Z),
      AccessWordValid C n W → GeometryValid C n W G →
    ∀ Rminus Rplus : CorridorCut Z,
      CorridorValid C n G minus Rminus →
      CorridorValid C n G plus Rplus →
      range Rminus.lifted ≠ range Rplus.lifted →
      ¬ GeometricPathEq Rplus.lambda (G.tau ∘ Rminus.lambda)) := Iff.rfl
