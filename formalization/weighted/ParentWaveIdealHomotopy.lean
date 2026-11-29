import ParentWaveIdealBanks
import ParentWaveHomotopyBanks
import Mathlib.Topology.Homotopy.Basic

/-!
# Physical relative homotopies preserve the actual ideal ends

The compact physical homotopy has uniform bank collars. Its lift to the
independently defined slit completion is therefore jointly continuous,
including the two entire endpoint edges.
-/

namespace ParentWaveIdealHomotopy

open Set Complex Metric Function Filter MarkedSlitTransport ParentWaveIdealBanks
open ParentWaveHomotopyBanks
open scoped Topology

noncomputable section

theorem lower_coordinate {M : Marking} {p : ℂ × ℝ}
    (hp : p ∈ lowerEndingAtom M) :
    p.2 = -Real.sqrt (radicand M p.1) := by
  have hs := hp.1.1
  have hr := Real.sq_sqrt (radicand_nonneg M p.1)
  have hn := Real.sqrt_nonneg (radicand M p.1)
  have hv := hp.2.2
  nlinarith

theorem upper_coordinate {M : Marking} {p : ℂ × ℝ}
    (hp : p ∈ upperEndingAtom M) :
    p.2 = Real.sqrt (radicand M p.1) := by
  have hs := hp.1.1
  have hr := Real.sq_sqrt (radicand_nonneg M p.1)
  have hn := Real.sqrt_nonneg (radicand M p.1)
  have hv := hp.2.2
  nlinarith

theorem idealArc_coordinate {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) (t : Parameter) :
    (Γ t).2 = curveHeight M (projectCurve Γ) t := by
  by_cases h0 : t = initial
  · subst t
    simpa only [curveHeight,ite_true,projectCurve,ContinuousMap.coe_mk]
      using lower_coordinate hΓ.first_end
  by_cases h1 : t = terminal
  · subst t
    have hi : ((Γ terminal).1).im = 0 := hΓ.last_end.2.1.1
    simpa only [curveHeight,if_neg h0,projectCurve,ContinuousMap.coe_mk,height,
      hi,lt_self_iff_false,ite_false] using upper_coordinate hΓ.last_end
  · have ht : t ∈ parameterInterior := by
      refine ⟨lt_of_le_of_ne t.2.1 ?_,lt_of_le_of_ne t.2.2 ?_⟩
      · intro h
        exact h0 (Subtype.ext h.symm)
      · intro h
        exact h1 (Subtype.ext h)
    simp only [curveHeight,if_neg h0,projectCurve,ContinuousMap.coe_mk]
    exact height_unique_off_slit M (hΓ.inside t ht).2 (hΓ.on_surface t)

def homotopyHeight (M : Marking) (F : C(Parameter × Parameter,ℂ))
    (p : Parameter × Parameter) : ℝ :=
  if p.2 = initial then -Real.sqrt (radicand M (F p)) else height M (F p)

theorem homotopyHeight_continuous (M : Marking) (F : C(Parameter × Parameter,ℂ))
    (hlower : ∃ ε > 0,∀ s t : Parameter,0 < (t:ℝ) → (t:ℝ) < ε → (F (s,t)).im < 0)
    (hupper : ∃ ε > 0,∀ s t : Parameter,1-ε < (t:ℝ) → (t:ℝ) < 1 → 0 < (F (s,t)).im)
    (hlast : ∀ s,(F (s,terminal)).im = 0)
    (havoid : ∀ s t,t ∈ parameterInterior → F (s,t) ∉ M.slit) :
    Continuous (homotopyHeight M F) := by
  have hr : Continuous (fun p => Real.sqrt (radicand M (F p))) :=
    ((radicand_continuous M).comp F.continuous).sqrt
  have ht : Continuous (fun p : Parameter × Parameter => (p.2:ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,t⟩
  by_cases ht0 : t = initial
  · subst t
    obtain ⟨ε,hε,hbank⟩ := hlower
    apply hr.neg.continuousAt.congr_of_eventuallyEq
    have he : ∀ᶠ p : Parameter × Parameter in 𝓝 (s,initial),(p.2:ℝ) < ε :=
      ht.continuousAt.eventually (gt_mem_nhds hε)
    filter_upwards [he] with p hp
    by_cases hp0 : p.2 = initial
    · simp [homotopyHeight,hp0]
    · have hpp : 0 < (p.2:ℝ) := lt_of_le_of_ne p.2.2.1 (by
        intro h
        exact hp0 (Subtype.ext h.symm))
      simp [homotopyHeight,hp0,height,hbank p.1 p.2 hpp hp]
  by_cases ht1 : t = terminal
  · subst t
    obtain ⟨ε,hε,hbank⟩ := hupper
    let δ := min ε (1/2:ℝ)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    apply hr.continuousAt.congr_of_eventuallyEq
    have he : ∀ᶠ p : Parameter × Parameter in 𝓝 (s,terminal),1-δ < (p.2:ℝ) :=
      ht.continuousAt.eventually (lt_mem_nhds (by change 1-δ < 1; linarith))
    filter_upwards [he] with p hp
    have hp0 : p.2 ≠ initial := by
      intro h
      have hdle : δ ≤ 1/2 := min_le_right _ _
      simp only [h,initial] at hp
      linarith
    by_cases hp1 : p.2 = terminal
    · have hi : (F p).im = 0 := by
        change (F (p.1,p.2)).im = 0
        rw [hp1]
        exact hlast p.1
      simp [homotopyHeight,hp0,height,hi]
    · have hpp : (p.2:ℝ) < 1 := lt_of_le_of_ne p.2.2.2 (by
        intro h
        exact hp1 (Subtype.ext h))
      have hpi : 0 < (F p).im := hbank p.1 p.2 (by
        have hdle : δ ≤ ε := min_le_left _ _
        linarith) hpp
      simp [homotopyHeight,hp0,height,not_lt_of_ge hpi.le]
  · have hti : t ∈ parameterInterior := by
      refine ⟨lt_of_le_of_ne t.2.1 ?_,lt_of_le_of_ne t.2.2 ?_⟩
      · intro h
        exact ht0 (Subtype.ext h.symm)
      · intro h
        exact ht1 (Subtype.ext h)
    have hc : ContinuousAt (height M) (F (s,t)) :=
      (height_continuousOn M).continuousAt
        ((slit_closed M).isOpen_compl.mem_nhds (havoid s t hti))
    apply (hc.comp F.continuous.continuousAt).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne ht0] with p hp
    change p.2 ≠ initial at hp
    simp [homotopyHeight,hp]

/-- A relative homotopy in the actual completed surface, fixing ideal
points rather than merely the physical endpoint coordinates. -/
def IdealRelHomotopy (M : Marking) (Γ Η : IdealCurve) : Prop :=
  ∃ H : C(Parameter × Parameter,ℂ × ℝ),
    (∀ t,H (initial,t) = Γ t) ∧
    (∀ t,H (terminal,t) = Η t) ∧
    (∀ s,H (s,initial) = Γ initial) ∧
    (∀ s,H (s,terminal) = Γ terminal) ∧
    (∀ s t,H (s,t) ∈ completion M) ∧
    ∀ s t,t ∈ parameterInterior → (H (s,t)).1 ∉ M.slit

/-- Every physical relative homotopy of proper-ended arcs lifts with
its two ideal endpoints fixed, and projection gives the converse. -/
theorem idealRelHomotopy_iff {M : Marking} {D E : Set ℂ} {Γ Η : IdealCurve}
    (hΓ : IdealArc M D Γ) (hΗ : IdealArc M E Η) :
    IdealRelHomotopy M Γ Η ↔ RelSlitHomotopy M (projectCurve Γ) (projectCurve Η) := by
  constructor
  · rintro ⟨H,h0,h1,hfirst,hlast,_,havoid⟩
    let F : C(Parameter × Parameter,ℂ) := ⟨fun p => (H p).1,H.continuous.fst⟩
    refine ⟨F,?_,?_,?_,?_,havoid⟩
    · intro t
      exact congrArg Prod.fst (h0 t)
    · intro t
      exact congrArg Prod.fst (h1 t)
    · intro s
      exact congrArg Prod.fst (hfirst s)
    · intro s
      exact congrArg Prod.fst (hlast s)
  · rintro ⟨F,h0,h1,hfirst,hlast,havoid⟩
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
    refine ⟨H,?_,?_,?_,?_,?_,havoid⟩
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

/-- Concatenation preserves the literal fixed endpoints and slit avoidance. -/
theorem relSlitHomotopy_trans {M : Marking} {γ η θ : Curve}
    (hγη : RelSlitHomotopy M γ η) (hηθ : RelSlitHomotopy M η θ) :
    RelSlitHomotopy M γ θ := by
  obtain ⟨F,hF0,hF1,hFfirst,hFlast,hFavoid⟩ := hγη
  obtain ⟨G,hG0,hG1,hGfirst,hGlast,hGavoid⟩ := hηθ
  let f : ContinuousMap.Homotopy γ η := ⟨F,hF0,hF1⟩
  let g : ContinuousMap.Homotopy η θ := ⟨G,hG0,hG1⟩
  have hfirst : η initial = γ initial := (hF1 initial).symm.trans (hFfirst terminal)
  have hlast : η terminal = γ terminal := (hF1 terminal).symm.trans (hFlast terminal)
  refine ⟨(f.trans g).toContinuousMap,(f.trans g).map_zero_left,
    (f.trans g).map_one_left,?_,?_,?_⟩
  · intro s
    change (f.trans g) (s,initial) = γ initial
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hFfirst _
    · exact (hGfirst _).trans hfirst
  · intro s
    change (f.trans g) (s,terminal) = γ terminal
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hFlast _
    · exact (hGlast _).trans hlast
  · intro s t ht
    change (f.trans g) (s,t) ∉ M.slit
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hFavoid _ _ ht
    · exact hGavoid _ _ ht

theorem leftClass_of_rel {M : Marking} {γ η : Curve}
    (hγη : RelSlitHomotopy M γ η) (hη : LeftClass M η) : LeftClass M γ := by
  obtain ⟨θ,hθ,hηθ⟩ := hη
  exact ⟨θ,hθ,relSlitHomotopy_trans hγη hηθ⟩

end
end ParentWaveIdealHomotopy

