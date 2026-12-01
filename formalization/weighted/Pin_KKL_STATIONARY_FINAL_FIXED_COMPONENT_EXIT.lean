import Mathlib
import StationaryPhysicalItinerary

/-!
Terminal stationary marked-path interface. The point type X is the final
fiber-product domain U^m, m = b+2. P, L, C are the native parent, final
restriction, and downstairs complementary path spaces; I, J are their
pulled and downstairs ideal-boundary point types. Path-space operations
are the native analytic objects (not proofs that eligible exits exist).
See the packet for the interpretation and its formalization boundary.
-/

open Set Function

namespace KKLStationaryFinal

def DegreeAtMost {I J : Type} (p : I → J) (E : Set I) (d : ℕ) : Prop :=
  ∀ y : J, Nonempty ({x : I // x ∈ E ∧ p x = y} ↪ Fin d)

def CertifiedTwo {I J : Type} (p : I → J) (E : Set I) : Prop :=
  E.Nonempty ∧ ∀ y ∈ p '' E,
    Nonempty ({x : I // x ∈ E ∧ p x = y} ≃ Fin 2)

/-- The composition of the actual one-step ideal-boundary covering maps. -/
def endProject (Z : ℕ → Type) (p : (n : ℕ) → Z (n + 1) → Z n) :
    (n : ℕ) → Z n → Z 0
  | 0, z => z
  | n + 1, z => endProject Z p n (p n z)

/-- Binary labels of the actual consecutive covering fibers. -/
def sheetCode (Z : ℕ → Type) (p : (n : ℕ) → Z (n + 1) → Z n)
    (label : (n : ℕ) → Z (n + 1) → Fin 2) : (n : ℕ) → Z n → ℕ
  | 0, _ => 0
  | n + 1, z => 2 * sheetCode Z p label n (p n z) + (label n z).val

/-- Shared source interface; no particular exit or target comparison is supplied. -/
structure Setting (X P L C I J : Type) [TopologicalSpace X]
    [MeasurableSpace P] [MeasurableSpace L] [MeasurableSpace C] where
  b : ℕ
  q : ℕ
  period : ℕ
  highType : b < q
  periodGeQ : q ≤ period
  F : ℂ → ℂ
  U : Set ℂ
  T : Set ℂ
  Kfilled : Set ℂ
  Kcal : Set ℂ
  D : Set ℂ
  Q0 : Set ℂ
  cycle : ℕ → Set ℂ
  cycleZero : cycle 0 = Q0
  cycleUnion : Kcal = ⋃ j < period, cycle j
  iota : X → ℂ
  f : X → ℂ
  graph : ℂ → X
  graphIota : ∀ z ∈ Kfilled, iota (graph z) = z
  graphF : ∀ z ∈ Kfilled, f (graph z) = (F^[b + 2]) z
  graphFilled : ∀ x : X, iota x ∈ Kfilled → graph (iota x) = x
  /- The two graph components already realized in the ledger. -/
  canonicalComponents : ∀ r : ℕ, (r = b ∨ r = b + 1) →
    ∃ x ∈ graph '' LoopsStationaryPhysicalItinerary.limbItinerary F D Q0 r,
      graph '' LoopsStationaryPhysicalItinerary.limbItinerary F D Q0 r =
        connectedComponentIn (f ⁻¹' Kcal) x
  canonicalImages : ∀ r : ℕ, (r = b ∨ r = b + 1) →
    f '' (graph '' LoopsStationaryPhysicalItinerary.limbItinerary F D Q0 r) =
      (F^[b + 2 - r]) '' Q0
  continuumDegree : Set X → ℕ
  canonicalContinuumDegreeTwo : ∀ r : ℕ, (r = b ∨ r = b + 1) →
    continuumDegree (graph '' LoopsStationaryPhysicalItinerary.limbItinerary F D Q0 r) = 2
  A : ℕ → Set P
  stationaryBorel : ∀ n ≤ b + 2, MeasurableSet (A n)
  stationaryNested : ∀ n < b + 2, A (n + 1) ⊆ A n
  parentTrace : P → Set ℂ
  sourceTrace : L → Set X
  targetTrace : C → Set ℂ
  sourceStart : L → I
  sourceFinish : L → I
  targetStart : C → J
  targetFinish : C → J
  sourceComponent : I → Option (Set X)
  targetComponent : J → Option (Set ℂ)
  sourceProper : L → Prop
  targetProper : C → Prop
  fineMarks : Set (Set I)
  fineMulti : ℕ → Set (Set I)
  coarseMarks : Set (Set I)
  sourceSubordinate : L → Set I → Prop
  targetMinimal : C → Prop
  iotaRetained : P → Set L
  /- Each one-step covering has at most two sheets. Label each fiber,
     without assuming a sharp degree or the total bound on a marked end. -/
  endAt : ℕ → Type
  endStep : (n : ℕ) → endAt (n + 1) → endAt n
  endSheet : (n : ℕ) → endAt (n + 1) → Fin 2
  endStep_inj : ∀ n < b + 2,
    Function.Injective (fun x : endAt (n + 1) => (endStep n x, endSheet n x))
  sourceEndId : I ≃ endAt (b + 2)
  targetEndId : J ≃ endAt 0
  fIdeal : I → J
  fIdeal_comp : ∀ x : I, targetEndId (fIdeal x) =
    endProject endAt endStep (b + 2) (sourceEndId x)
  coverPush : Set L → Set C
  coverPushTrace : ∀ B : Set L, ∀ γ ∈ coverPush B,
    ∃ β ∈ B, targetTrace γ = f '' sourceTrace β ∧
      ((targetStart γ = fIdeal (sourceStart β) ∧
        targetFinish γ = fIdeal (sourceFinish β)) ∨
       (targetFinish γ = fIdeal (sourceStart β) ∧
        targetStart γ = fIdeal (sourceFinish β)))
  WParent : Set P → ℝ
  WSource : Set L → ℝ
  WTarget : Set C → ℝ
  WRF : ℝ
  WRF_nonneg : 0 ≤ WRF
  /- KKL general covering pushforward bound, master 2075--2078. -/
  importedPushforward : ∀ (B : Set L) (E : Set I) (d : ℕ),
    MeasurableSet B →
    (∀ β ∈ B, sourceProper β) →
    (∀ β ∈ B, ∀ γ ∈ B, β ≠ γ → Disjoint (sourceTrace β) (sourceTrace γ)) →
    (∃ k : ℕ, E ∈ fineMulti k) →
    (∀ β ∈ B, sourceStart β ∈ E ∨ sourceFinish β ∈ E) →
    DegreeAtMost fIdeal E d →
    ∃ V : Set C, MeasurableSet V ∧ V ⊆ coverPush B ∧
      (∀ γ ∈ V, targetProper γ) ∧
      (∀ γ ∈ V, ∀ δ ∈ V, γ ≠ δ → Disjoint (targetTrace γ) (targetTrace δ)) ∧
      WSource B ≤ (d : ℝ) * WTarget V + 2 * (d : ℝ)

variable {X P L C I J : Type} [TopologicalSpace X]
  [MeasurableSpace P] [MeasurableSpace L] [MeasurableSpace C]

/-- Witness objects, deliberately not fields of the shared setting. -/
structure ExitData (s : Setting X P L C I J) where
  Q : Set X
  B : Set L
  E : Set I
  select : {x : P // x ∈ s.A (s.b + 2)} → L

/-- Actual terminal exit clauses; the selection resolves repeated incidences
by taking one occurrence per parent, not by counting a geometric path twice. -/
def ExitConditions (s : Setting X P L C I J) (e : ExitData s) : Prop :=
  e.Q = s.graph '' (s.iota '' e.Q) ∧
    (∃ x ∈ e.Q, e.Q = connectedComponentIn (s.f ⁻¹' s.Kcal) x) ∧
    e.E.Nonempty ∧ (∃ k : ℕ, e.E ∈ s.fineMulti k) ∧
    (∀ x ∈ e.E, s.sourceComponent x = some e.Q) ∧
    MeasurableSet e.B ∧ Measurable e.select ∧ Function.Injective e.select ∧
    e.B = Set.range e.select ∧
    (∀ β ∈ e.B, s.sourceProper β) ∧
    (∀ β ∈ e.B, ∀ γ ∈ e.B, β ≠ γ →
      Disjoint (s.sourceTrace β) (s.sourceTrace γ)) ∧
    (∀ α : {x : P // x ∈ s.A (s.b + 2)},
      let β := e.select α
      β ∈ s.iotaRetained α.1 ∧
      (∃ x ∈ s.sourceTrace β, s.sourceTrace β =
        connectedComponentIn ((s.f ⁻¹' s.Kcal)ᶜ ∩ s.iota ⁻¹' s.parentTrace α.1) x) ∧
      (∃ M ∈ s.fineMarks, s.sourceStart β ∈ M) ∧
      (∃ M ∈ s.fineMarks, s.sourceFinish β ∈ M) ∧
      (∀ k : ℕ, k ≤ 2 → ∀ M ∈ s.fineMulti k, ¬ s.sourceSubordinate β M) ∧
      (∀ M ∈ s.coarseMarks, ¬ s.sourceSubordinate β M) ∧
      ((s.sourceStart β ∈ e.E ∧
        ∃ Q' : Set X, Q'.Nonempty ∧ Q' ⊆ (s.f ⁻¹' s.Kcal) \ e.Q ∧
          s.sourceComponent (s.sourceFinish β) = some Q') ∨
       (s.sourceFinish β ∈ e.E ∧
        ∃ Q' : Set X, Q'.Nonempty ∧ Q' ⊆ (s.f ⁻¹' s.Kcal) \ e.Q ∧
          s.sourceComponent (s.sourceStart β) = some Q'))) ∧
    s.WParent (s.A (s.b + 2)) ≤ s.WSource e.B

end KKLStationaryFinal

namespace KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT
open KKLStationaryFinal

variable {X P L C I J : Type} [TopologicalSpace X]
  [MeasurableSpace P] [MeasurableSpace L] [MeasurableSpace C]

def Statement (s : Setting X P L C I J) : Prop :=
  ∃ e : ExitData s, ExitConditions s e

theorem statement_def (s : Setting X P L C I J) :
    Statement s ↔ ∃ e : ExitData s,
  e.Q = s.graph '' (s.iota '' e.Q) ∧
    (∃ x ∈ e.Q, e.Q = connectedComponentIn (s.f ⁻¹' s.Kcal) x) ∧
    e.E.Nonempty ∧ (∃ k : ℕ, e.E ∈ s.fineMulti k) ∧
    (∀ x ∈ e.E, s.sourceComponent x = some e.Q) ∧
    MeasurableSet e.B ∧ Measurable e.select ∧ Function.Injective e.select ∧
    e.B = Set.range e.select ∧
    (∀ β ∈ e.B, s.sourceProper β) ∧
    (∀ β ∈ e.B, ∀ γ ∈ e.B, β ≠ γ →
      Disjoint (s.sourceTrace β) (s.sourceTrace γ)) ∧
    (∀ α : {x : P // x ∈ s.A (s.b + 2)},
      let β := e.select α
      β ∈ s.iotaRetained α.1 ∧
      (∃ x ∈ s.sourceTrace β, s.sourceTrace β =
        connectedComponentIn ((s.f ⁻¹' s.Kcal)ᶜ ∩ s.iota ⁻¹' s.parentTrace α.1) x) ∧
      (∃ M ∈ s.fineMarks, s.sourceStart β ∈ M) ∧
      (∃ M ∈ s.fineMarks, s.sourceFinish β ∈ M) ∧
      (∀ k : ℕ, k ≤ 2 → ∀ M ∈ s.fineMulti k, ¬ s.sourceSubordinate β M) ∧
      (∀ M ∈ s.coarseMarks, ¬ s.sourceSubordinate β M) ∧
      ((s.sourceStart β ∈ e.E ∧
        ∃ Q' : Set X, Q'.Nonempty ∧ Q' ⊆ (s.f ⁻¹' s.Kcal) \ e.Q ∧
          s.sourceComponent (s.sourceFinish β) = some Q') ∨
       (s.sourceFinish β ∈ e.E ∧
        ∃ Q' : Set X, Q'.Nonempty ∧ Q' ⊆ (s.f ⁻¹' s.Kcal) \ e.Q ∧
          s.sourceComponent (s.sourceStart β) = some Q'))) ∧
    s.WParent (s.A (s.b + 2)) ≤ s.WSource e.B := Iff.rfl

end KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT
