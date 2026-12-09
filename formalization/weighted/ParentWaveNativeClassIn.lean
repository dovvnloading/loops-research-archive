import ParentWaveNativeClass
import ParentWaveIdealHomotopyIn

/-!
# Every-collar classes with homotopies inside the actual outer domain

The finite-domain predicate records the full homotopy inside that domain.
For sufficiently large physical disks it is exactly the original parent
leaf class, by explicit thin collars, convex interpolation, and the
existing slit-fixing disk compression.
-/

namespace ParentWaveNativeClassIn

open Set Function MarkedSlitTransport ParentWaveIdealBanks ParentWaveIdealHomotopy
open ParentWaveIdealHomotopyIn ParentWaveNativeClass ParentWaveThinReference ParentWaveThinCollar

noncomputable section

set_option backward.isDefEq.respectTransparency false

def EveryCollarSubordinateIn (M : Marking) (D : Set ℂ) (Γ : IdealCurve) : Prop :=
  ∀ U : Set (ℂ × ℝ),IsOpen U → leftBase M ⊆ U →
    ∃ Η : IdealCurve,IdealArc M D Η ∧ range Η ⊆ U ∧ IdealRelHomotopyIn M D Γ Η

theorem idealArc_mono {M : Marking} {D E : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) (hDE : D ⊆ E) : IdealArc M E Γ :=
  { hΓ with inside := fun t ht => ⟨hDE (hΓ.inside t ht).1,(hΓ.inside t ht).2⟩ }

theorem EveryCollarSubordinateIn.forget {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : EveryCollarSubordinateIn M D Γ) : EveryCollarSubordinate M Γ := by
  intro U hU hbase
  obtain ⟨Η,hΗ,hΗU,hΓΗ⟩ := hΓ U hU hbase
  exact ⟨Η,idealArc_mono hΗ (subset_univ _),hΗU,hΓΗ.forget⟩

/-- Concatenation keeps every intermediate physical path in the domain. -/
theorem relSlitHomotopyIn_trans {M : Marking} {D : Set ℂ} {γ η θ : Curve}
    (hγη : RelSlitHomotopyIn M D γ η) (hηθ : RelSlitHomotopyIn M D η θ) :
    RelSlitHomotopyIn M D γ θ := by
  obtain ⟨F⟩ := hγη
  obtain ⟨G⟩ := hηθ
  have hfirst : η initial = γ initial :=
    (F.map_one_left initial).symm.trans (F.prop terminal).1
  have hlast : η terminal = γ terminal :=
    (F.map_one_left terminal).symm.trans (F.prop terminal).2.1
  let G' : ContinuousMap.HomotopyWith η θ (RelativeSlitPath M D γ) :=
    { toHomotopy := G.toHomotopy
      prop' := fun s => ⟨(G.prop s).1.trans hfirst,
        (G.prop s).2.1.trans hlast,(G.prop s).2.2⟩ }
  exact ⟨F.trans G'⟩

/-- Affine interpolation between actual left references stays inside any
convex physical outer domain containing both reference interiors. -/
theorem leftReference_relSlitHomotopyIn {M : Marking} {D : Set ℂ} {γ η : Curve}
    (hD : Convex ℝ D) (hγ : LeftReference M.left γ) (hη : LeftReference M.left η)
    (h0 : γ initial = η initial) (h1 : γ terminal = η terminal)
    (hγD : ∀ t ∈ parameterInterior,γ t ∈ D)
    (hηD : ∀ t ∈ parameterInterior,η t ∈ D) :
    RelSlitHomotopyIn M D γ η := by
  let F : C(Parameter × Parameter,ℂ) :=
    ⟨fun p => (1-(p.1:ℝ)) • γ p.2 + (p.1:ℝ) • η p.2,by fun_prop⟩
  have hre (s t : Parameter) : (F (s,t)).re =
      (1-(s:ℝ))*(γ t).re+(s:ℝ)*(η t).re := by simp [F]
  have him (s t : Parameter) : (F (s,t)).im =
      (1-(s:ℝ))*(γ t).im+(s:ℝ)*(η t).im := by simp [F]
  refine ⟨{ toContinuousMap := F
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    simp [F]
  · intro t
    simp [F]
  · intro s
    refine ⟨?_,?_,?_⟩
    · change (1-(s:ℝ)) • γ initial+(s:ℝ) • η initial = γ initial
      rw [← h0,← add_smul]
      simp
    · change (1-(s:ℝ)) • γ terminal+(s:ℝ) • η terminal = γ terminal
      rw [← h1,← add_smul]
      simp
    · intro t ht
      refine ⟨?_,?_⟩
      · exact hD (hγD t ht) (hηD t ht) (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
      · intro hslit
        rcases lt_trichotomy (t:ℝ) (1/2) with h | h | h
        · have hneg := affine_lt (hγ.below t ht.1 h) (hη.below t ht.1 h) s.2.1 s.2.2
          rw [← him] at hneg
          exact (ne_of_lt hneg) hslit.1
        · have htm : t = middle := Subtype.ext h
          have hleft := affine_lt hγ.crossing_re hη.crossing_re s.2.1 s.2.2
          rw [← hre] at hleft
          exact (not_le_of_gt hleft) (htm ▸ hslit.2.1)
        · have hpos := affine_lt (neg_neg_of_pos (hγ.above t h ht.2))
            (neg_neg_of_pos (hη.above t h ht.2)) s.2.1 s.2.2
          have hactual := him s t
          have hzero : (F (s,t)).im = 0 := hslit.1
          nlinarith

/-- A class represented by an actual homotopy inside an open convex
outer domain is subordinate there to every ideal collar. -/
theorem everyCollarSubordinateIn_of_leftClassIn {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) (hD : IsOpen D) (hconvex : Convex ℝ D)
    (hbaseD : ∀ p ∈ leftBase M,p.1 ∈ D)
    (hleft : LeftClassIn M D (projectCurve Γ)) : EveryCollarSubordinateIn M D Γ := by
  intro U hU hbase
  let V : Set (ℂ × ℝ) := U ∩ Prod.fst ⁻¹' D
  have hV : IsOpen V := hU.inter (hD.preimage continuous_fst)
  have hbaseV : leftBase M ⊆ V := fun p hp => ⟨hbase hp,hbaseD p hp⟩
  let x : ℝ := (projectCurve Γ initial).re
  let y : ℝ := (projectCurve Γ terminal).re
  have hx : x ∈ Ioo M.first M.second := hΓ.first_end.2.1.2
  have hy : y ∈ Ioo M.first M.second := hΓ.last_end.2.1.2
  obtain ⟨Η,hΗ,hΗV,hΗref,hΗ0,hΗ1⟩ := exists_idealArc_in_neighborhood M hx hy hV hbaseV
  have hΗD : IdealArc M D Η := { hΗ with
    inside := fun t ht => ⟨(hΗV ⟨t,rfl⟩).2,(hΗ.inside t ht).2⟩ }
  refine ⟨Η,hΗD,fun p hp => (hΗV hp).1,(idealRelHomotopyIn_iff hΓ hΗD).mpr ?_⟩
  obtain ⟨η,hη,hΓη⟩ := hleft
  have hdata : η initial = projectCurve Γ initial ∧
      η terminal = projectCurve Γ terminal ∧ ∀ t ∈ parameterInterior,η t ∈ D := by
    obtain ⟨F⟩ := hΓη
    refine ⟨(F.map_one_left initial).symm.trans (F.prop terminal).1,
      (F.map_one_left terminal).symm.trans (F.prop terminal).2.1,?_⟩
    intro t ht
    rw [← F.map_one_left t]
    exact ((F.prop terminal).2.2 t ht).1
  apply relSlitHomotopyIn_trans hΓη
  apply leftReference_relSlitHomotopyIn hconvex hη hΗref
  · rw [hdata.1]
    change projectCurve Γ initial = (Η initial).1
    rw [hΗ0]
    apply Complex.ext
    · rfl
    · exact hΓ.first_end.2.1.1
  · rw [hdata.2.1]
    change projectCurve Γ terminal = (Η terminal).1
    rw [hΗ1]
    apply Complex.ext
    · rfl
    · exact hΓ.last_end.2.1.1
  · exact hdata.2.2
  · intro t ht
    exact (hΗD.inside t ht).1


/-- The whole ideal base projects into every disk containing the marked
slit with positive radial margin. -/
theorem leftBase_project_mem_ball (M : Marking) {R B : ℝ}
    (hl : |M.left| ≤ R) (hr : |M.right| ≤ R) (hRB : R < B) :
    ∀ p ∈ leftBase M,p.1 ∈ Metric.ball (0:ℂ) B := by
  intro p hp
  have he : p.1 = ((p.1.re:ℝ):ℂ) := by
    apply Complex.ext
    · rfl
    · exact hp.2.1
  rw [Metric.mem_ball,dist_zero_right,he,Complex.norm_real,Real.norm_eq_abs]
  apply lt_of_le_of_lt _ hRB
  apply abs_le.mpr
  constructor
  · exact (abs_le.mp hl).1.trans hp.2.2.1
  · exact (hp.2.2.2.trans M.second_lt_right).le.trans (abs_le.mp hr).2

/-- In the actual sufficiently large target disk, the original parent
leaf is exactly the ideal every-collar class with all homotopies confined
to that disk. -/
theorem parentLeaf_iff_everyCollarSubordinateIn_ball {M : Marking} {R B : ℝ}
    {Γ : IdealCurve} (hΓ : IdealArc M (Metric.ball (0:ℂ) B) Γ)
    (hR : 0 < R) (hl : |M.left| ≤ R) (hr : |M.right| ≤ R)
    (hB : 2*(R+1) < B) :
    ParentLeaf M (Metric.ball (0:ℂ) B) (projectCurve Γ) ↔
      EveryCollarSubordinateIn M (Metric.ball (0:ℂ) B) Γ := by
  constructor
  · intro hparent
    apply everyCollarSubordinateIn_of_leftClassIn hΓ Metric.isOpen_ball (convex_ball _ _)
      (leftBase_project_mem_ball M hl hr (by linarith))
    exact hparent.leftClassIn_ball hR hl hr hB
  · intro hsub
    exact (parentLeaf_iff_everyCollarSubordinate hΓ).mpr hsub.forget

/-- The same finite-disk native predicate is exactly the literal
relative homotopy class already used by the target-disk transport. -/
theorem everyCollarSubordinateIn_ball_iff_leftClassIn {M : Marking} {R B : ℝ}
    {Γ : IdealCurve} (hΓ : IdealArc M (Metric.ball (0:ℂ) B) Γ)
    (hR : 0 < R) (hl : |M.left| ≤ R) (hr : |M.right| ≤ R)
    (hB : 2*(R+1) < B) :
    EveryCollarSubordinateIn M (Metric.ball (0:ℂ) B) Γ ↔
      LeftClassIn M (Metric.ball (0:ℂ) B) (projectCurve Γ) := by
  constructor
  · intro hsub
    exact ((parentLeaf_iff_everyCollarSubordinateIn_ball hΓ hR hl hr hB).mpr hsub).leftClassIn_ball
      hR hl hr hB
  · intro hleft
    exact everyCollarSubordinateIn_of_leftClassIn hΓ Metric.isOpen_ball (convex_ball _ _)
      (leftBase_project_mem_ball M hl hr (by linarith)) hleft

end
end ParentWaveNativeClassIn
