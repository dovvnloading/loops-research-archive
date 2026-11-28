import ParentWaveThinReference

/-!
# Thin proper arcs in every neighborhood of the ideal left base

The construction has a continuous zero-depth limit on the independently
defined slit completion. Compactness then gives actual positive-depth
parent references in every open neighborhood of the complete base arc.
-/

namespace ParentWaveThinCollar

open Set Function MarkedSlitTransport ParentWaveIdealBanks ParentWaveThinReference

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem radicand_reference_middle (M : Marking) (x y : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    radicand M (reference M.left x y δ middle) = 0 := by
  rw [reference_middle]
  rcases lt_or_eq_of_le hδ with hp | he
  · exact radicand_real_outside M (Or.inl (by linarith))
  · rw [← he,sub_zero,radicand_real M]
    · simp
    · exact ⟨le_rfl,(M.left_lt_first.trans
        (M.first_lt_second.trans M.second_lt_right)).le⟩

/-- The continuous signed square-root coordinate follows the lower bank
before the midpoint and the upper bank after it. -/
def nativeHeight (M : Marking) (x y : ℝ) (p : Parameter × Parameter) : ℝ :=
  if (p.2:ℝ) ≤ 1/2 then -Real.sqrt (radicand M (reference M.left x y p.1 p.2))
    else Real.sqrt (radicand M (reference M.left x y p.1 p.2))

theorem nativeHeight_continuous (M : Marking) (x y : ℝ) :
    Continuous (nativeHeight M x y) := by
  have hc : Continuous (fun p : Parameter × Parameter =>
      Real.sqrt (radicand M (reference M.left x y p.1 p.2))) :=
    ((radicand_continuous M).comp (reference_joint_continuous M.left x y)).sqrt
  apply hc.neg.if_le hc (continuous_subtype_val.comp continuous_snd) continuous_const
  intro p hp
  have hpm : p.2 = middle := Subtype.ext hp
  change -Real.sqrt (radicand M (reference M.left x y p.1 p.2)) =
    Real.sqrt (radicand M (reference M.left x y p.1 p.2))
  rw [hpm,radicand_reference_middle M x y p.1.2.1]
  simp

/-- A genuine continuous two-parameter family in the algebraic completion. -/
def nativeJoint (M : Marking) (x y : ℝ) : C(Parameter × Parameter,ℂ × ℝ) :=
  ⟨fun p => (reference M.left x y p.1 p.2,nativeHeight M x y p),
    (reference_joint_continuous M.left x y).prodMk (nativeHeight_continuous M x y)⟩

def nativeReference (M : Marking) (x y : ℝ) (δ : Parameter) : IdealCurve :=
  ⟨fun t => nativeJoint M x y (δ,t),
    (nativeJoint M x y).continuous.comp (continuous_const.prodMk continuous_id)⟩

@[simp] theorem nativeReference_project (M : Marking) (x y : ℝ) (δ : Parameter) :
    projectCurve (nativeReference M x y δ) = reference M.left x y δ := by
  ext t
  rfl

@[simp] theorem nativeReference_initial (M : Marking) (x y : ℝ) (δ : Parameter) :
    nativeReference M x y δ initial =
      ((x:ℂ),-Real.sqrt (radicand M (x:ℂ))) := by
  apply Prod.ext
  · exact reference_initial _ _ _ _
  · change (if (initial:ℝ) ≤ 1/2 then
        -Real.sqrt (radicand M (reference M.left x y δ initial)) else
        Real.sqrt (radicand M (reference M.left x y δ initial))) = _
    rw [if_pos (by norm_num [initial]),reference_initial]

@[simp] theorem nativeReference_terminal (M : Marking) (x y : ℝ) (δ : Parameter) :
    nativeReference M x y δ terminal =
      ((y:ℂ),Real.sqrt (radicand M (y:ℂ))) := by
  apply Prod.ext
  · exact reference_terminal _ _ _ _
  · change (if (terminal:ℝ) ≤ 1/2 then
        -Real.sqrt (radicand M (reference M.left x y δ terminal)) else
        Real.sqrt (radicand M (reference M.left x y δ terminal))) = _
    rw [if_neg (by norm_num [terminal]),reference_terminal]

/-- Every depth, including zero, lies on the independent completion. -/
theorem nativeJoint_on_surface (M : Marking) (x y : ℝ) (p : Parameter × Parameter) :
    nativeJoint M x y p ∈ completion M := by
  constructor
  · change (nativeHeight M x y p)^2 = radicand M (reference M.left x y p.1 p.2)
    unfold nativeHeight
    split_ifs <;> simp [Real.sq_sqrt (radicand_nonneg M _)]
  · change 0 ≤ (reference M.left x y p.1 p.2).im * nativeHeight M x y p
    have hbase : 0 ≤ (p.1:ℝ)*(p.2:ℝ)*(1-(p.2:ℝ)) :=
      mul_nonneg (mul_nonneg p.1.2.1 p.2.2.1) (sub_nonneg.mpr p.2.2.2)
    unfold nativeHeight
    split_ifs with ht
    · apply mul_nonneg_of_nonpos_of_nonpos
      · change (p.1:ℝ)*(p.2:ℝ)*(1-(p.2:ℝ))*(2*(p.2:ℝ)-1) ≤ 0
        exact mul_nonpos_of_nonneg_of_nonpos hbase (by linarith)
      · exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    · apply mul_nonneg
      · change 0 ≤ (p.1:ℝ)*(p.2:ℝ)*(1-(p.2:ℝ))*(2*(p.2:ℝ)-1)
        exact mul_nonneg hbase (by linarith)
      · exact Real.sqrt_nonneg _

/-- Positive depths are proper-ended ideal arcs whose physical projection
is the original parent leaf. -/
theorem nativeReference_idealArc (M : Marking) {x y : ℝ} {δ : Parameter}
    (hx : x ∈ Ioo M.first M.second) (hy : y ∈ Ioo M.first M.second)
    (hδ : 0 < (δ:ℝ)) : IdealArc M univ (nativeReference M x y δ) := by
  have hp := reference_parentLeaf M hx hy hδ
  refine ⟨fun t => nativeJoint_on_surface M x y (δ,t),?_,?_,?_,?_⟩
  · refine ⟨nativeJoint_on_surface M x y (δ,initial),?_,?_⟩
    · simpa only [nativeReference_initial,Marking.ends,Complex.ofReal_im,Complex.ofReal_re,mem_Ioo]
        using And.intro (show (0:ℝ)=0 from rfl) hx
    · rw [nativeReference_initial]
      exact neg_neg_of_pos (Real.sqrt_pos.mpr (radicand_pos_on_ending_atom M
        (by simpa [Marking.ends] using And.intro (show (0:ℝ)=0 from rfl) hx)))
  · refine ⟨nativeJoint_on_surface M x y (δ,terminal),?_,?_⟩
    · simpa only [nativeReference_terminal,Marking.ends,Complex.ofReal_im,Complex.ofReal_re,mem_Ioo]
        using And.intro (show (0:ℝ)=0 from rfl) hy
    · rw [nativeReference_terminal]
      exact Real.sqrt_pos.mpr (radicand_pos_on_ending_atom M
        (by simpa [Marking.ends] using And.intro (show (0:ℝ)=0 from rfl) hy))
  · intro t ht
    exact ⟨mem_univ _,hp.avoids t ht⟩
  · intro s hs t ht he
    exact hp.simple hs ht (congrArg Prod.fst he)


/-- The zero-depth family runs only on the actual left boundary base. -/
theorem nativeReference_zero_mem_base (M : Marking) {x y : ℝ}
    (hx : x ∈ Ioo M.first M.second) (hy : y ∈ Ioo M.first M.second)
    (t : Parameter) : nativeReference M x y initial t ∈ leftBase M := by
  refine ⟨nativeJoint_on_surface M x y (initial,t),?_,?_,?_⟩
  · change imaginaryCoordinate 0 t = 0
    simp [imaginaryCoordinate]
  · change M.left ≤ realCoordinate M.left x y 0 t
    by_cases ht : (t:ℝ) ≤ 1/2
    · rw [realCoordinate_of_le ht]
      have hprod : 0 ≤ (1-2*(t:ℝ))*(x-M.left) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (M.left_lt_first.trans hx.1).le)
      nlinarith
    · rw [realCoordinate_of_ge (lt_of_not_ge ht).le]
      have hprod : 0 ≤ (2*(t:ℝ)-1)*(y-M.left) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (M.left_lt_first.trans hy.1).le)
      nlinarith
  · change realCoordinate M.left x y 0 t < M.second
    have ha : M.left < M.second := M.left_lt_first.trans M.first_lt_second
    by_cases ht : (t:ℝ) ≤ 1/2
    · rw [realCoordinate_of_le ht]
      simpa only [sub_zero] using
        affine_lt hx.2 ha (show 0 ≤ 2*(t:ℝ) by linarith [t.2.1]) (by linarith : 2*(t:ℝ) ≤ 1)
    · rw [realCoordinate_of_ge (lt_of_not_ge ht).le]
      have h := affine_lt ha hy.2 (show 0 ≤ 2*(t:ℝ)-1 by linarith)
        (show 2*(t:ℝ)-1 ≤ 1 by linarith [t.2.2])
      nlinarith

/-- Every open neighborhood of the full ideal base contains a genuine
positive-depth reference with the original endpoint atoms. -/
theorem exists_nativeReference_in_neighborhood (M : Marking) {x y : ℝ}
    (hx : x ∈ Ioo M.first M.second) (hy : y ∈ Ioo M.first M.second)
    {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hbase : leftBase M ⊆ U) :
    ∃ δ : Parameter,0 < (δ:ℝ) ∧ range (nativeReference M x y δ) ⊆ U := by
  have hn : IsOpen ((nativeJoint M x y) ⁻¹' U) :=
    hU.preimage (nativeJoint M x y).continuous
  have hzero : ({initial} : Set Parameter) ×ˢ (univ : Set Parameter) ⊆
      (nativeJoint M x y) ⁻¹' U := by
    rintro ⟨s,t⟩ ⟨hs,_⟩
    have hs0 : s = initial := mem_singleton_iff.mp hs
    subst s
    exact hbase (nativeReference_zero_mem_base M hx hy t)
  obtain ⟨u,v,hu,_,hi,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=initial)) isCompact_univ hn hzero
  obtain ⟨ε,hε,hεu⟩ := Metric.isOpen_iff.mp hu initial (hi (mem_singleton initial))
  let d : ℝ := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let δ : Parameter := ⟨d,hd.le,hd1⟩
  have hδu : δ ∈ u := by
    apply hεu
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |d-0| < ε
    rw [sub_zero,abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨δ,hd,?_⟩
  rintro p ⟨t,rfl⟩
  exact huv ⟨hδu,hv (mem_univ t)⟩

/-- The collar witness is a proper ideal arc with a canonical parent
projection and the literal prescribed ideal endpoints. -/
theorem exists_idealArc_in_neighborhood (M : Marking) {x y : ℝ}
    (hx : x ∈ Ioo M.first M.second) (hy : y ∈ Ioo M.first M.second)
    {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hbase : leftBase M ⊆ U) :
    ∃ Γ : IdealCurve,IdealArc M univ Γ ∧ range Γ ⊆ U ∧
      LeftReference M.left (projectCurve Γ) ∧
      Γ initial = ((x:ℂ),-Real.sqrt (radicand M (x:ℂ))) ∧
      Γ terminal = ((y:ℂ),Real.sqrt (radicand M (y:ℂ))) := by
  obtain ⟨δ,hδ,hUδ⟩ := exists_nativeReference_in_neighborhood M hx hy hU hbase
  refine ⟨nativeReference M x y δ,nativeReference_idealArc M hx hy hδ,hUδ,?_,
    nativeReference_initial M x y δ,nativeReference_terminal M x y δ⟩
  rw [nativeReference_project]
  exact reference_leftReference (M.left_lt_first.trans hx.1)
    (M.left_lt_first.trans hy.1) hδ

end
end ParentWaveThinCollar
