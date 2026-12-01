import Pin_KKL_STATIONARY_TWO_OCCURRENCE_BINDER
import Pin_KKL_STATIONARY_MARKED_ACCESS_ITINERARY

open Set Function
namespace StationaryPin

/-- The already constructed local degree-two graph/collar data.
No retained path is required to enter this collar. -/
structure CollarGeometry (Z : Type*) where
  Vn : Set Z
  W1 : Set Z
  graph : Z → Z
  tau : Z → Z
  centralTau : Z → Z

def targetMark {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] (S : Setting X V) (D : OccurrenceData S Z) : Set Z :=
  D.embed '' (S.physical.F '' S.physical.Q 0)

def sourceAnnulus {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] (S : Setting X V) (D : OccurrenceData S Z)
    (n : ℕ) (G : CollarGeometry Z) : Set Z :=
  G.Vn \ (D.embed '' S.physical.Q n)

def targetAnnulus {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] (S : Setting X V) (D : OccurrenceData S Z)
    (G : CollarGeometry Z) : Set Z :=
  G.W1 \ targetMark S D

def degreeMap {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (n : ℕ) : Z → Z :=
  C.ambientF^[n+1]

def centralAnnulus {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z]
    (S : Setting X V) (D : OccurrenceData S Z) (W : AccessWord X Z) : Set Z :=
  (W.separator 0).U \ (D.embed '' S.physical.Q 0)

/-- Source §5.1 and the graph identities (7.2a); the fiber description
specifies exactly two sheets, independently of any marked route. -/
def GeometryValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (n : ℕ) (W : AccessWord X Z) (G : CollarGeometry Z) : Prop :=
  G.Vn = (W.separator n).U ∧ C.jordan G.Vn ∧ C.jordan G.W1 ∧
  IsOpen G.Vn ∧ IsOpen G.W1 ∧
  D.embed '' S.physical.Q n ⊆ G.Vn ∧ targetMark S D ⊆ G.W1 ∧
  G.Vn ∩ (degreeMap C n) ⁻¹' targetMark S D = D.embed '' S.physical.Q n ∧
  (∀ z ∈ G.Vn, D.I (n+1) (G.graph z) = z ∧
    D.P (n+1) (G.graph z) = degreeMap C n z) ∧
  ContinuousOn G.graph G.Vn ∧
  C.conformal G.Vn (W.separator 0).U (C.ambientF^[n]) ∧
  (C.ambientF^[n]) '' sourceAnnulus S D n G = centralAnnulus S D W ∧
  MapsTo G.centralTau (centralAnnulus S D W) (centralAnnulus S D W) ∧
  ContinuousOn G.centralTau (centralAnnulus S D W) ∧
  (∀ z ∈ centralAnnulus S D W, G.centralTau z ≠ z ∧
    G.centralTau (G.centralTau z) = z ∧ C.ambientF (G.centralTau z) = C.ambientF z) ∧
  (∀ z ∈ sourceAnnulus S D n G,
    (C.ambientF^[n]) (G.tau z) = G.centralTau ((C.ambientF^[n]) z)) ∧
  MapsTo (degreeMap C n) (sourceAnnulus S D n G) (targetAnnulus S D G) ∧
  degreeMap C n '' sourceAnnulus S D n G = targetAnnulus S D G ∧
  IsConnected (sourceAnnulus S D n G) ∧ IsConnected (targetAnnulus S D G) ∧
  MapsTo G.tau (sourceAnnulus S D n G) (sourceAnnulus S D n G) ∧
  ContinuousOn G.tau (sourceAnnulus S D n G) ∧
  (∀ z ∈ sourceAnnulus S D n G, G.tau z ≠ z ∧ G.tau (G.tau z) = z ∧
    degreeMap C n (G.tau z) = degreeMap C n z) ∧
  (∀ x ∈ sourceAnnulus S D n G, ∀ y ∈ sourceAnnulus S D n G,
    degreeMap C n x = degreeMap C n y → y = x ∨ y = G.tau x)

/-- Data of a single retained connected crosscut and its complete
parameter occurrence inside the final full restriction. -/
structure CorridorCut (Z : Type*) where
  lambda : OpenPath Z
  lifted : OpenPath Z
  window : UnitOpen → UnitOpen
  a : ℝ
  c : ℝ
  forward : Bool
  startEnd : Z
  finishEnd : Z
  targetStart : Z
  targetFinish : Z

def EmbeddedPath {Z : Type*} [TopologicalSpace Z] (p : OpenPath Z) : Prop :=
  ∃ e : UnitOpen ≃ₜ range p, ∀ t, p t = (e t : Z)

/-- Equality of the *parameter* occurrence as well as the three
geometric images rules out re-entry, hidden sheet changes and merely
local germ containment. -/
def CorridorValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V} {D : OccurrenceData S Z}
    (C : CollarData D) (n : ℕ) (G : CollarGeometry Z) (T : Tower Z)
    (R : CorridorCut Z) : Prop :=
  Window R.window R.a R.c R.forward ∧
  ProperEnds (sourceAnnulus S D n G) (C.primeEnds G.Vn)
    R.lambda R.startEnd R.finishEnd ∧
  EmbeddedPath R.lambda ∧ EmbeddedPath R.lifted ∧
  (∀ t, R.lifted t = T.prefix (n+1) (R.window t) ∧
    R.lifted t = G.graph (R.lambda t)) ∧
  ProperEnds (targetAnnulus S D G) (C.primeEnds G.W1)
    (degreeMap C n ∘ R.lambda) R.targetStart R.targetFinish ∧
  EmbeddedPath (degreeMap C n ∘ R.lambda) ∧
  (∃ e : range R.lambda ≃ₜ range (degreeMap C n ∘ R.lambda),
    ∀ z, (e z : Z) = degreeMap C n z) ∧
  {t : UnitOpen | D.P (n+1) (T.prefix (n+1) t) ∈ targetAnnulus S D G} =
    range R.window ∧
  D.P (n+1) '' range (T.prefix (n+1)) ∩ targetAnnulus S D G =
    D.P (n+1) '' range R.lifted ∧
  D.P (n+1) '' range R.lifted = degreeMap C n '' range R.lambda

end StationaryPin

open StationaryPin
/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_SELECTED_CORRIDOR_CONFINEMENT.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∀ (u : ℝ) (deep : Z) (minus plus : Tower Z),
      BoundPair D (n+1) alpha u deep minus plus →
    ∀ (W : AccessWord X Z) (G : CollarGeometry Z),
      AccessWordValid C n W → GeometryValid C n W G →
      ∃ Rminus Rplus : CorridorCut Z,
        CorridorValid C n G minus Rminus ∧
        CorridorValid C n G plus Rplus ∧
        range Rminus.lifted ≠ range Rplus.lifted

theorem KKL_STATIONARY_SELECTED_CORRIDOR_CONFINEMENT.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_SELECTED_CORRIDOR_CONFINEMENT.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z) (C : CollarData D),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∀ (u : ℝ) (deep : Z) (minus plus : Tower Z),
      BoundPair D (n+1) alpha u deep minus plus →
    ∀ (W : AccessWord X Z) (G : CollarGeometry Z),
      AccessWordValid C n W → GeometryValid C n W G →
      ∃ Rminus Rplus : CorridorCut Z,
        CorridorValid C n G minus Rminus ∧
        CorridorValid C n G plus Rplus ∧
        range Rminus.lifted ≠ range Rplus.lifted) := Iff.rfl
