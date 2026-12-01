import Pin_KKL_STATIONARY_INCOMING_WINDOW_ANCHOR

open Set Function
namespace StationaryPin

/-- All full stage paths and their provenance, before any later
truncation. The data alone do not assert survival or properness. -/
structure Stage (Z : Type*) where
  gamma : OpenPath Z
  beta : OpenPath Z
  window : UnitOpen → UnitOpen
  a : ℝ
  c : ℝ
  forward : Bool
  component : Set Z
  sheet : Set Z
  parent : Set Z
  attachment : Set Z
  startEnd : Z
  finishEnd : Z
  outStart : Z
  outFinish : Z
  startInterval : Set Z
  finishInterval : Set Z

def StageValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V}
    (D : OccurrenceData S Z) (r : ℕ) (previous : OpenPath Z)
    (E : Stage Z) : Prop :=
  ProperEnds D.step D.stepBoundary E.gamma E.startEnd E.finishEnd ∧
  range E.gamma ⊆ E.component ∧
  E.component = connectedComponentIn (D.step ∩ D.iota ⁻¹' range previous)
    (E.gamma midParam) ∧
  Window E.window E.a E.c E.forward ∧
  (∀ t, D.iota (E.gamma t) = previous (E.window t)) ∧
  (∀ t, E.beta t = D.f (E.gamma t)) ∧
  ProperEnds D.base D.baseBoundary E.beta E.outStart E.outFinish ∧
  D.fineMarked E.gamma ∧
  E.startInterval ∈ D.fineIntervals ∧ E.finishInterval ∈ D.fineIntervals ∧
  E.startEnd ∈ E.startInterval ∧ E.finishEnd ∈ E.finishInterval ∧
  (¬ ∃ J ∈ D.coarseIntervals, D.subordinate E.gamma J) ∧
  D.sheetOf r E.component E.sheet ∧ D.parentOf r E.component E.parent ∧
  D.attachmentOf r E.component E.attachment

/-- The full segmented tower with all cumulative windows and actual
prefix traces. Prefix coordinates can be strict truncations. -/
structure Tower (Z : Type*) where
  beta : ℕ → OpenPath Z
  prefix : ℕ → OpenPath Z
  stage : ℕ → Stage Z
  cumulative : ℕ → ℕ → UnitOpen → UnitOpen
  fullStart : Z
  fullFinish : Z

def TowerValid {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V}
    (D : OccurrenceData S Z) (h : ℕ) (alpha : OpenPath Z)
    (T : Tower Z) : Prop :=
  T.beta 0 = alpha ∧
  (∀ r, 0 < r → r ≤ h →
    StageValid D r (T.beta (r-1)) (T.stage r) ∧ T.beta r = (T.stage r).beta) ∧
  (∀ r ≤ h, T.cumulative r r = id) ∧
  (∀ r m, r ≤ m → m < h →
    T.cumulative r (m+1) = T.cumulative r m ∘ (T.stage (m+1)).window) ∧
  (∀ m, 0 < m → m ≤ h →
    Continuous (T.prefix m) ∧ range (T.prefix m) ⊆ D.pulled m ∧
    (∀ t, D.I m (T.prefix m t) = alpha (T.cumulative 0 m t)) ∧
    (∀ t, D.P m (T.prefix m t) = T.beta m t) ∧
    (∀ r, 0 < r → r ≤ m → ∀ t,
      D.coord m r (T.prefix m t) = (T.stage r).gamma (T.cumulative r m t))) ∧
  ProperEnds (D.pulled h) (D.pulledBoundary h) (T.prefix h) T.fullStart T.fullFinish ∧
  T.beta h ∈ D.output h ∧ D.Wave h (D.output h)

/-- The two portions use the same marked contact occurrence, with
the induced orientation from BL0 to the non-BL0 end. -/
def RouteEnds {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V}
    (D : OccurrenceData S Z) (h : ℕ) (alpha : OpenPath Z)
    (u : ℝ) (deep : Z) (incoming : Bool) (T : Tower Z) : Prop :=
  if incoming then
    Window (T.cumulative 0 h) 0 u true ∧ T.fullFinish = deep ∧
      D.markedLift h T.fullStart (D.blEnd alpha)
  else
    Window (T.cumulative 0 h) u 1 true ∧ T.fullStart = deep ∧
      D.markedLift h T.fullFinish (D.otherEnd alpha)

/-- Actual two-route record. The separated windows are occurrence
distinctness; no equality or inequality of untagged terminal images
is imposed by this definition. -/
def BoundPair {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V}
    (D : OccurrenceData S Z) (h : ℕ) (alpha : OpenPath Z)
    (u : ℝ) (deep : Z) (minus plus : Tower Z) : Prop :=
  0 < u ∧ u < 1 ∧ D.contactAt h alpha u deep ∧
  TowerValid D h alpha minus ∧ TowerValid D h alpha plus ∧
  RouteEnds D h alpha u deep true minus ∧ RouteEnds D h alpha u deep false plus

end StationaryPin

open StationaryPin
/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_TWO_OCCURRENCE_BINDER.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∃ (u : ℝ) (deep : Z) (minus plus : Tower Z),
      BoundPair D (n+1) alpha u deep minus plus

theorem KKL_STATIONARY_TWO_OCCURRENCE_BINDER.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_TWO_OCCURRENCE_BINDER.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z),
    ∀ n, S.b ≤ n → n < S.b+2 →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∃ (u : ℝ) (deep : Z) (minus plus : Tower Z),
      BoundPair D (n+1) alpha u deep minus plus) := Iff.rfl
