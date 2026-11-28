import ParentWaveIdealHomotopy
import MarkedSlitDiskHomotopy

/-!
# Relative ideal homotopies inside the physical outer domain

The lift to the slit completion leaves the physical projection unchanged.
Consequently every stage of a physical homotopy remains in the same
prescribed outer domain after lifting, including for finite target disks.
-/

namespace ParentWaveIdealHomotopyIn

open Set Complex Metric Function Filter MarkedSlitTransport ParentWaveIdealBanks
open ParentWaveHomotopyBanks ParentWaveIdealHomotopy
open scoped Topology

noncomputable section

/-- A homotopy fixing the actual ideal endpoints and staying over the
specified outer domain in the interior of every intermediate path. -/
def IdealRelHomotopyIn (M : Marking) (D : Set ℂ) (Γ Η : IdealCurve) : Prop :=
  ∃ H : C(Parameter × Parameter,ℂ × ℝ),
    (∀ t,H (initial,t) = Γ t) ∧
    (∀ t,H (terminal,t) = Η t) ∧
    (∀ s,H (s,initial) = Γ initial) ∧
    (∀ s,H (s,terminal) = Γ terminal) ∧
    (∀ s t,H (s,t) ∈ completion M) ∧
    ∀ s t,t ∈ parameterInterior → (H (s,t)).1 ∈ D \ M.slit

theorem IdealRelHomotopyIn.forget {M : Marking} {D : Set ℂ} {Γ Η : IdealCurve}
    (h : IdealRelHomotopyIn M D Γ Η) : IdealRelHomotopy M Γ Η := by
  obtain ⟨H,h0,h1,hfirst,hlast,hsurface,hinside⟩ := h
  exact ⟨H,h0,h1,hfirst,hlast,hsurface,fun s t ht => (hinside s t ht).2⟩

theorem IdealRelHomotopyIn.mono {M : Marking} {D E : Set ℂ} {Γ Η : IdealCurve}
    (h : IdealRelHomotopyIn M D Γ Η) (hDE : D ⊆ E) :
    IdealRelHomotopyIn M E Γ Η := by
  obtain ⟨H,h0,h1,hfirst,hlast,hsurface,hinside⟩ := h
  refine ⟨H,h0,h1,hfirst,hlast,hsurface,?_⟩
  intro s t ht
  exact ⟨hDE (hinside s t ht).1,(hinside s t ht).2⟩

/-- The independent completed-surface homotopy and the existing physical
relative homotopy agree inside the same outer domain. The witness
constructed by lifting has exactly the original physical projection. -/
theorem idealRelHomotopyIn_iff {M : Marking} {D U V : Set ℂ} {Γ Η : IdealCurve}
    (hΓ : IdealArc M U Γ) (hΗ : IdealArc M V Η) :
    IdealRelHomotopyIn M D Γ Η ↔
      RelSlitHomotopyIn M D (projectCurve Γ) (projectCurve Η) := by
  constructor
  · rintro ⟨H,h0,h1,hfirst,hlast,_,hinside⟩
    refine ⟨{
      toContinuousMap := ⟨fun p => (H p).1,H.continuous.fst⟩
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      exact congrArg Prod.fst (h0 t)
    · intro t
      exact congrArg Prod.fst (h1 t)
    · intro s
      exact ⟨congrArg Prod.fst (hfirst s),congrArg Prod.fst (hlast s),
        fun t ht => hinside s t ht⟩
  · rintro ⟨P⟩
    let F : C(Parameter × Parameter,ℂ) := P.toHomotopy.toContinuousMap
    have h0 : ∀ t,F (initial,t) = projectCurve Γ t := P.map_zero_left
    have h1 : ∀ t,F (terminal,t) = projectCurve Η t := P.map_one_left
    have hfirst : ∀ s,F (s,initial) = projectCurve Γ initial :=
      fun s => (P.prop s).1
    have hlast : ∀ s,F (s,terminal) = projectCurve Γ terminal :=
      fun s => (P.prop s).2.1
    have hinside : ∀ s t,t ∈ parameterInterior → F (s,t) ∈ D \ M.slit :=
      fun s t ht => (P.prop s).2.2 t ht
    have havoid : ∀ s t,t ∈ parameterInterior → F (s,t) ∉ M.slit :=
      fun s t ht => (hinside s t ht).2
    have hlower := uniform_lower_bank M (projectCurve Γ) F hΓ.first_end.2.1
      hΓ.project_lower h0 hfirst havoid
    have hupper := uniform_upper_bank M (projectCurve Γ) F hΓ.last_end.2.1
      hΓ.project_upper h0 hlast havoid
    have hlastim : ∀ s,(F (s,terminal)).im = 0 := by
      intro s
      rw [hlast]
      exact hΓ.last_end.2.1.1
    let H : C(Parameter × Parameter,ℂ × ℝ) :=
      ⟨fun p => (F p,homotopyHeight M F p),F.continuous.prodMk
        (homotopyHeight_continuous M F hlower hupper hlastim havoid)⟩
    refine ⟨H,?_,?_,?_,?_,?_,hinside⟩
    · intro t
      apply Prod.ext (h0 t)
      change homotopyHeight M F (initial,t) = (Γ t).2
      rw [idealArc_coordinate hΓ t]
      simp only [homotopyHeight,curveHeight,h0]
    · intro t
      apply Prod.ext (h1 t)
      change homotopyHeight M F (terminal,t) = (Η t).2
      rw [idealArc_coordinate hΗ t]
      simp only [homotopyHeight,curveHeight,h1]
    · intro s
      apply Prod.ext (hfirst s)
      change homotopyHeight M F (s,initial) = (Γ initial).2
      rw [idealArc_coordinate hΓ initial]
      simp only [homotopyHeight,curveHeight,hfirst]
    · intro s
      apply Prod.ext (hlast s)
      change homotopyHeight M F (s,terminal) = (Γ terminal).2
      rw [idealArc_coordinate hΓ terminal]
      simp only [homotopyHeight,curveHeight,hlast]
    · intro s t
      change (F (s,t),homotopyHeight M F (s,t)) ∈ completion M
      by_cases ht0 : t = initial
      · subst t
        simp only [homotopyHeight]
        refine ⟨?_,?_⟩
        · simp [Real.sq_sqrt (radicand_nonneg M _)]
        · rw [hfirst]
          have hi : (projectCurve Γ initial).im = 0 := hΓ.first_end.2.1.1
          simp [hi]
      · simp only [homotopyHeight,if_neg ht0]
        exact graph_mem_completion M (F (s,t))

end
end ParentWaveIdealHomotopyIn

