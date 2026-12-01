import Pin_KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT

open Set KKLStationaryFinal

namespace KKL_STATIONARY_TYPED_BOUNDED_DEGREE_PUSHFORWARD

variable {X P L C I J : Type} [TopologicalSpace X]
  [MeasurableSpace P] [MeasurableSpace L] [MeasurableSpace C]

def DegreeChoice (s : Setting X P L C I J) (e : ExitData s) (d : ℕ) : Prop :=
  DegreeAtMost s.fIdeal e.E d ∧
    ((CertifiedTwo s.fIdeal e.E ∧ d = 2) ∨
      (¬ CertifiedTwo s.fIdeal e.E ∧ d ≤ 2 ^ (s.b + 2) ∧ d ≠ 2))

def RawPush (s : Setting X P L C I J) (e : ExitData s) (d : ℕ) (V : Set C) : Prop :=
  MeasurableSet V ∧ V ⊆ s.coverPush e.B ∧
    (∀ γ ∈ V, s.targetProper γ) ∧
    (∀ γ ∈ V, ∀ δ ∈ V, γ ≠ δ → Disjoint (s.targetTrace γ) (s.targetTrace δ)) ∧
    s.WSource e.B ≤ (d : ℝ) * s.WTarget V + 2 * (d : ℝ)

/-- The very same extracted lamination must have the native comparison type. -/
def NativeComparison (s : Setting X P L C I J) (V : Set C) : Prop :=
  (∃ j : ℕ, j < s.period ∧ ∀ γ ∈ V, s.targetMinimal γ ∧
      ∃ k : ℕ, k < s.period ∧ k ≠ j ∧
        ((s.targetComponent (s.targetStart γ) = some (s.cycle j) ∧
          s.targetComponent (s.targetFinish γ) = some (s.cycle k)) ∨
         (s.targetComponent (s.targetFinish γ) = some (s.cycle j) ∧
          s.targetComponent (s.targetStart γ) = some (s.cycle k)))) ∧
    s.WTarget V ≤ 2 * s.WRF

def WidthConclusion (s : Setting X P L C I J) : Prop :=
  s.WParent (s.A (s.b + 2)) ≤
      (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + s.WRF) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ s.WRF →
      s.WParent (s.A (s.b + 2)) ≤
        (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + 1 / ε) * s.WRF)

def Statement (s : Setting X P L C I J) : Prop :=
  ∀ e : ExitData s, ExitConditions s e →
    ∃ d : ℕ, ∃ V : Set C,
      DegreeChoice s e d ∧ RawPush s e d V ∧ NativeComparison s V ∧ WidthConclusion s

theorem statement_def (s : Setting X P L C I J) :
    Statement s ↔ ∀ e : ExitData s, (e.Q = s.graph '' (s.iota '' e.Q) ∧
    (∃ x ∈ e.Q, e.Q = connectedComponentIn (s.f ⁻¹' s.Kcal) x) ∧
    e.E.Nonempty ∧ (∃ k : ℕ, e.E ∈ s.fineMulti k) ∧
    (∀ x ∈ e.E, s.sourceComponent x = some e.Q) ∧
    MeasurableSet e.B ∧ Measurable e.choose ∧ Function.Injective e.choose ∧
    e.B = Set.range e.choose ∧
    (∀ β ∈ e.B, s.sourceProper β) ∧
    (∀ β ∈ e.B, ∀ γ ∈ e.B, β ≠ γ →
      Disjoint (s.sourceTrace β) (s.sourceTrace γ)) ∧
    (∀ α : {x : P // x ∈ s.A (s.b + 2)},
      let β := e.choose α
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
    s.WParent (s.A (s.b + 2)) ≤ s.WSource e.B) →
      ∃ d : ℕ, ∃ V : Set C,
        (DegreeAtMost s.fIdeal e.E d ∧
    ((CertifiedTwo s.fIdeal e.E ∧ d = 2) ∨
      (¬ CertifiedTwo s.fIdeal e.E ∧ d ≤ 2 ^ (s.b + 2) ∧ d ≠ 2))) ∧
        (MeasurableSet V ∧ V ⊆ s.coverPush e.B ∧
    (∀ γ ∈ V, s.targetProper γ) ∧
    (∀ γ ∈ V, ∀ δ ∈ V, γ ≠ δ → Disjoint (s.targetTrace γ) (s.targetTrace δ)) ∧
    s.WSource e.B ≤ (d : ℝ) * s.WTarget V + 2 * (d : ℝ)) ∧
        ((∃ j : ℕ, j < s.period ∧ ∀ γ ∈ V, s.targetMinimal γ ∧
      ∃ k : ℕ, k < s.period ∧ k ≠ j ∧
        ((s.targetComponent (s.targetStart γ) = some (s.cycle j) ∧
          s.targetComponent (s.targetFinish γ) = some (s.cycle k)) ∨
         (s.targetComponent (s.targetFinish γ) = some (s.cycle j) ∧
          s.targetComponent (s.targetStart γ) = some (s.cycle k)))) ∧
    s.WTarget V ≤ 2 * s.WRF) ∧
        (s.WParent (s.A (s.b + 2)) ≤
      (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + s.WRF) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ s.WRF →
      s.WParent (s.A (s.b + 2)) ≤
        (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + 1 / ε) * s.WRF)) := Iff.rfl

end KKL_STATIONARY_TYPED_BOUNDED_DEGREE_PUSHFORWARD
