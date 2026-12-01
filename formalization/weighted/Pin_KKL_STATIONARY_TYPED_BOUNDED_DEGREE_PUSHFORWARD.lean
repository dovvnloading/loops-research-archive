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
    s.WParent (s.A (s.b + 2)) ≤ s.WSource e.B) →
      ∃ d : ℕ, ∃ V : Set C,
        ((∀ y : J, Nonempty ({x : I // x ∈ e.E ∧ s.fIdeal x = y} ↪ Fin d)) ∧
        (((e.E.Nonempty ∧ ∀ y ∈ s.fIdeal '' e.E,
          Nonempty ({x : I // x ∈ e.E ∧ s.fIdeal x = y} ≃ Fin 2)) ∧ d = 2) ∨
         (¬ (e.E.Nonempty ∧ ∀ y ∈ s.fIdeal '' e.E,
          Nonempty ({x : I // x ∈ e.E ∧ s.fIdeal x = y} ≃ Fin 2)) ∧
          d ≤ 2 ^ (s.b + 2) ∧ d ≠ 2))) ∧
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

/-- The one remaining compatibility proposition: the imported extraction
must be realizable by a lamination with the native comparison type,
for the very same exit and an admissible degree. -/
def RemainingConstruction (s : Setting X P L C I J) : Prop :=
  ∀ e : ExitData s, ExitConditions s e →
    ∃ d : ℕ, ∃ V : Set C,
      DegreeChoice s e d ∧ RawPush s e d V ∧ NativeComparison s V

private theorem sheetCode_lt (s : Setting X P L C I J) (n : ℕ)
    (x : s.endAt n) :
    sheetCode s.endAt s.endStep s.endSheet n x < 2 ^ n := by
  induction n with
  | zero => simp [sheetCode]
  | succ n ih =>
    have h := ih (s.endStep n x)
    have hlast := (s.endSheet n x).isLt
    change 2 * sheetCode s.endAt s.endStep s.endSheet n (s.endStep n x) +
      (s.endSheet n x).val < 2 ^ (n + 1)
    rw [pow_succ]
    omega

private theorem code_injective (s : Setting X P L C I J) (n : ℕ)
    (hn : n ≤ s.b + 2) :
    Function.Injective (fun x : s.endAt n =>
      (endProject s.endAt s.endStep n x, sheetCode s.endAt s.endStep s.endSheet n x)) := by
  induction n with
  | zero =>
    intro x y h
    exact congrArg Prod.fst h
  | succ n ih =>
    intro x y h
    have hp : endProject s.endAt s.endStep n (s.endStep n x) =
        endProject s.endAt s.endStep n (s.endStep n y) := congrArg Prod.fst h
    have hc : 2 * sheetCode s.endAt s.endStep s.endSheet n (s.endStep n x) +
        (s.endSheet n x).val =
        2 * sheetCode s.endAt s.endStep s.endSheet n (s.endStep n y) +
        (s.endSheet n y).val := congrArg Prod.snd h
    have hx := (s.endSheet n x).isLt
    have hy := (s.endSheet n y).isLt
    have hprev : sheetCode s.endAt s.endStep s.endSheet n (s.endStep n x) =
        sheetCode s.endAt s.endStep s.endSheet n (s.endStep n y) := by omega
    have hlast : (s.endSheet n x).val = (s.endSheet n y).val := by omega
    have hs : s.endStep n x = s.endStep n y := ih (by omega) (Prod.ext hp hprev)
    exact s.endStep_inj n (by omega) (Prod.ext hs (Fin.ext hlast))

/- A fiber over any ideal point has at most 2^m points on the entire
chosen marked end. The code uses all stages, not the continuum degree. -/
private theorem safeDegree (s : Setting X P L C I J) (E : Set I) :
    DegreeAtMost s.fIdeal E (2 ^ (s.b + 2)) := by
  intro y
  refine ⟨⟨fun x => ⟨sheetCode s.endAt s.endStep s.endSheet (s.b + 2)
    (s.sourceEndId x.1), sheetCode_lt s (s.b + 2) (s.sourceEndId x.1)⟩, ?_⟩⟩
  intro x z hz
  apply Subtype.ext
  apply s.sourceEndId.injective
  apply code_injective s (s.b + 2) le_rfl
  apply Prod.ext
  · calc
      endProject s.endAt s.endStep (s.b + 2) (s.sourceEndId x.1) =
          s.targetEndId (s.fIdeal x.1) := (s.fIdeal_comp x.1).symm
      _ = s.targetEndId (s.fIdeal z.1) := by rw [x.2.2, z.2.2]
      _ = endProject s.endAt s.endStep (s.b + 2) (s.sourceEndId z.1) :=
        s.fIdeal_comp z.1
  · exact congrArg Fin.val hz

private theorem sharpDegree (s : Setting X P L C I J) (E : Set I)
    (h : CertifiedTwo s.fIdeal E) : DegreeAtMost s.fIdeal E 2 := by
  classical
  intro y
  by_cases hy : y ∈ s.fIdeal '' E
  · exact ⟨(Classical.choice (h.2 y hy)).toEmbedding⟩
  · refine ⟨⟨fun x => False.elim (hy ⟨x.1, x.2.1, x.2.2⟩), ?_⟩⟩
    intro x z _
    exact False.elim (hy ⟨x.1, x.2.1, x.2.2⟩)

private theorem budget_gt_two (b : ℕ) : 2 < (2 : ℕ) ^ (b + 2) := by
  have h : 0 < (2 : ℕ) ^ b := by positivity
  rw [pow_add]
  norm_num <;> omega

private theorem rawFor (s : Setting X P L C I J) (e : ExitData s)
    (he : ExitConditions s e) :
    ∃ d : ℕ, ∃ V : Set C, DegreeChoice s e d ∧ RawPush s e d V := by
  classical
  rcases he with ⟨_, _, _, hMark, _, hB, _, _, hRange, hProper, hDisjoint, hSelect, _⟩
  have hEnds : ∀ β ∈ e.B, s.sourceStart β ∈ e.E ∨ s.sourceFinish β ∈ e.E := by
    intro β hβ
    rw [hRange] at hβ
    rcases hβ with ⟨α, rfl⟩
    rcases hSelect α with ⟨_, _, _, _, _, _, hEnd⟩
    exact hEnd.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  by_cases h : CertifiedTwo s.fIdeal e.E
  · have hDegree := sharpDegree s e.E h
    obtain ⟨V, hV⟩ := s.importedPushforward e.B e.E 2
      hB hProper hDisjoint hMark hEnds hDegree
    exact ⟨2, V, ⟨hDegree, Or.inl ⟨h, rfl⟩⟩, hV⟩
  · have hDegree := safeDegree s e.E
    obtain ⟨V, hV⟩ := s.importedPushforward e.B e.E (2 ^ (s.b + 2))
      hB hProper hDisjoint hMark hEnds hDegree
    exact ⟨2 ^ (s.b + 2), V,
      ⟨hDegree, Or.inr ⟨h, le_rfl, ne_of_gt (budget_gt_two s.b)⟩⟩, hV⟩

private theorem widthArithmetic (s : Setting X P L C I J) (e : ExitData s)
    (he : ExitConditions s e) (d : ℕ) (V : Set C)
    (hd : DegreeChoice s e d) (hp : RawPush s e d V) (hc : NativeComparison s V) :
    WidthConclusion s := by
  have hdom : s.WParent (s.A (s.b + 2)) ≤ s.WSource e.B := by
    rcases he with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  have hdBound : d ≤ 2 ^ (s.b + 2) := by
    rcases hd.2 with h | h
    · rw [h.2]
      exact le_of_lt (budget_gt_two s.b)
    · exact h.2.1
  have hdReal : (d : ℝ) ≤ ((2 ^ (s.b + 2) : ℕ) : ℝ) := by
    exact_mod_cast hdBound
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hR : 0 ≤ 1 + s.WRF := by linarith [s.WRF_nonneg]
  have hMain : s.WParent (s.A (s.b + 2)) ≤
      (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + s.WRF) := by
    calc
      s.WParent (s.A (s.b + 2)) ≤ s.WSource e.B := hdom
      _ ≤ (d : ℝ) * s.WTarget V + 2 * (d : ℝ) := hp.2.2.2.2
      _ ≤ (d : ℝ) * (2 * s.WRF) + 2 * (d : ℝ) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hc.2 hd0) (2 * (d : ℝ))
      _ = (2 * (d : ℝ)) * (1 + s.WRF) := by ring
      _ ≤ (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + s.WRF) :=
        mul_le_mul_of_nonneg_right (by linarith) hR
  refine ⟨hMain, ?_⟩
  intro ε hε hlow
  have hratio : 1 ≤ s.WRF / ε :=
    (le_div_iff₀ hε).2 (by simpa using hlow)
  have hrec : 1 ≤ (1 / ε) * s.WRF := by
    calc
      1 ≤ s.WRF / ε := hratio
      _ = (1 / ε) * s.WRF := by ring
  have hAbsorb : 1 + s.WRF ≤ (1 + 1 / ε) * s.WRF := by
    calc
      1 + s.WRF ≤ (1 / ε) * s.WRF + s.WRF := add_le_add_left hrec s.WRF
      _ = (1 + 1 / ε) * s.WRF := by ring
  calc
    s.WParent (s.A (s.b + 2)) ≤
        (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + s.WRF) := hMain
    _ ≤ (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * ((1 + 1 / ε) * s.WRF) :=
      mul_le_mul_of_nonneg_left hAbsorb (by positivity)
    _ = (2 * ((2 ^ (s.b + 2) : ℕ) : ℝ)) * (1 + 1 / ε) * s.WRF := by ring

/-- The prerequisite supplies a real exit witness. For every such witness
the covering-degree calculation and imported extraction follow. The
full target is equivalent to precisely the remaining compatible
native-comparison construction. -/
theorem decomposition (s : Setting X P L C I J)
    (hExit : KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT.Statement s) :
    (∃ e : ExitData s, ExitConditions s e ∧
      ∃ d : ℕ, ∃ V : Set C, DegreeChoice s e d ∧ RawPush s e d V) ∧
    (Statement s ↔ RemainingConstruction s) := by
  constructor
  · obtain ⟨e, he⟩ := hExit
    exact ⟨e, he, rawFor s e he⟩
  · constructor
    · intro h e he
      obtain ⟨d, V, hd, hp, hc, _⟩ := h e he
      exact ⟨d, V, hd, hp, hc⟩
    · intro h e he
      obtain ⟨d, V, hd, hp, hc⟩ := h e he
      exact ⟨d, V, hd, hp, hc, widthArithmetic s e he d V hd hp hc⟩

end KKL_STATIONARY_TYPED_BOUNDED_DEGREE_PUSHFORWARD
