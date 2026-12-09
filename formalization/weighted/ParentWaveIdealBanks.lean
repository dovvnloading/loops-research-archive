import MarkedSlitTransport
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Complex.ReImTopology

/-!
# An explicit ideal-bank completion of the physical slit surface

The completion is defined independently as a closed subset of the product
of the complex plane and the real line. Over the complement of the slit
it has exactly one point over each physical point. Over the slit it has
the two roots of an ellipse equation, joined at the two tips.
-/

namespace ParentWaveIdealBanks

open Set Complex Metric Function Filter MarkedSlitTransport
open scoped Topology

noncomputable section

def radicand (M : Marking) (z : ℂ) : ℝ :=
  (‖(z-(M.left:ℂ))*(z-(M.right:ℂ))‖ -
    ((z-(M.left:ℂ))*(z-(M.right:ℂ))).re)/2

def height (M : Marking) (z : ℂ) : ℝ :=
  if z.im < 0 then -Real.sqrt (radicand M z) else Real.sqrt (radicand M z)

/-- The intrinsic slit completion, with no endpoint predicates in its definition. -/
def completion (M : Marking) : Set (ℂ × ℝ) :=
  {p | p.2^2 = radicand M p.1 ∧ 0 ≤ p.1.im * p.2}

def graph (M : Marking) (z : ℂ) : ℂ × ℝ := (z,height M z)

theorem radicand_continuous (M : Marking) : Continuous (radicand M) := by
  unfold radicand
  fun_prop

theorem radicand_nonneg (M : Marking) (z : ℂ) : 0 ≤ radicand M z :=
  div_nonneg (sub_nonneg.mpr (Complex.re_le_norm _)) (by norm_num)

theorem radicand_real (M : Marking) {x : ℝ}
    (hx : x ∈ Icc M.left M.right) :
    radicand M (x:ℂ) = (x-M.left)*(M.right-x) := by
  have hp : (x-M.left)*(x-M.right) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)
  simp only [radicand,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re,abs_of_nonpos hp]
  ring

theorem radicand_real_outside (M : Marking) {x : ℝ}
    (hx : x < M.left ∨ M.right < x) : radicand M (x:ℂ) = 0 := by
  have had : M.left < M.right :=
    M.left_lt_first.trans (M.first_lt_second.trans M.second_lt_right)
  have hp : 0 ≤ (x-M.left)*(x-M.right) := by
    rcases hx with hx | hx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le)
        (sub_nonpos.mpr (hx.trans had).le)
    · exact mul_nonneg (sub_nonneg.mpr (had.trans hx).le) (sub_nonneg.mpr hx.le)
  simp only [radicand,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re,abs_of_nonneg hp,
    sub_self,zero_div]

theorem radicand_zero_of_real_off_slit (M : Marking) {z : ℂ}
    (hz : z ∉ M.slit) (hi : z.im = 0) : radicand M z = 0 := by
  have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hi]
  rw [he]
  apply radicand_real_outside M
  by_contra h
  push Not at h
  exact hz ⟨hi,h.1,h.2⟩

theorem radicand_pos_on_ending_atom (M : Marking) {z : ℂ}
    (hz : M.ends z) : 0 < radicand M z := by
  have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hz.1]
  have hl : M.left < z.re := M.left_lt_first.trans hz.2.1
  have hr : z.re < M.right := hz.2.2.trans M.second_lt_right
  rw [he,radicand_real M ⟨hl.le,hr.le⟩]
  exact mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)

theorem height_sq (M : Marking) (z : ℂ) :
    (height M z)^2 = radicand M z := by
  unfold height
  split_ifs <;> simp [Real.sq_sqrt (radicand_nonneg M z)]

theorem graph_mem_completion (M : Marking) (z : ℂ) : graph M z ∈ completion M := by
  refine ⟨height_sq M z,?_⟩
  change 0 ≤ z.im * height M z
  unfold height
  split_ifs with hz
  · exact mul_nonneg_of_nonpos_of_nonpos hz.le (neg_nonpos.mpr (Real.sqrt_nonneg _))
  · exact mul_nonneg (le_of_not_gt hz) (Real.sqrt_nonneg _)

theorem completion_closed (M : Marking) : IsClosed (completion M) := by
  exact (isClosed_eq (continuous_snd.pow 2)
    ((radicand_continuous M).comp continuous_fst)).inter
      (isClosed_le continuous_const ((Complex.continuous_im.comp continuous_fst).mul continuous_snd))

/-- The extra coordinate is uniquely determined at every point of the
open physical surface. It is genuinely doubled only on the slit. -/
theorem height_unique_off_slit (M : Marking) {z : ℂ} {v : ℝ}
    (hz : z ∉ M.slit) (hv : (z,v) ∈ completion M) : v = height M z := by
  have hsq : v^2 = radicand M z := hv.1
  have hsign : 0 ≤ z.im*v := hv.2
  have hs := Real.sq_sqrt (radicand_nonneg M z)
  have hroot := Real.sqrt_nonneg (radicand M z)
  unfold height
  by_cases hi : z.im = 0
  · rw [radicand_zero_of_real_off_slit M hz hi] at hsq
    have hv0 : v = 0 := sq_eq_zero_iff.mp hsq
    simp [hi,hv0,radicand_zero_of_real_off_slit M hz hi]
  · by_cases hn : z.im < 0
    · have hvn : v ≤ 0 := by nlinarith
      rw [if_pos hn]
      nlinarith
    · have hvp : 0 ≤ v := by
        have hip : 0 < z.im := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hi)
        nlinarith
      rw [if_neg hn]
      nlinarith

theorem height_continuousOn (M : Marking) :
    ContinuousOn (height M) (M.slitᶜ) := by
  apply ContinuousOn.if
  · intro z hz
    have hi : z.im = 0 := by
      simpa only [Complex.frontier_setOf_im_lt,mem_setOf_eq] using hz.2
    simp [radicand_zero_of_real_off_slit M hz.1 hi]
  · exact ((radicand_continuous M).sqrt.neg).continuousOn
  · exact ((radicand_continuous M).sqrt).continuousOn

theorem graph_continuousOn (M : Marking) : ContinuousOn (graph M) (M.slitᶜ) :=
  continuousOn_id.prodMk (height_continuousOn M)

/-- The two ideal ending atoms are actual open subarcs of the completed
boundary; they are specified by the sign of a continuous coordinate. -/
def lowerEndingAtom (M : Marking) : Set (ℂ × ℝ) :=
  {p | p ∈ completion M ∧ M.ends p.1 ∧ p.2 < 0}

def upperEndingAtom (M : Marking) : Set (ℂ × ℝ) :=
  {p | p ∈ completion M ∧ M.ends p.1 ∧ 0 < p.2}

theorem slit_closed (M : Marking) : IsClosed M.slit :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const))

abbrev IdealCurve := C(Parameter, ℂ × ℝ)

def projectCurve (Γ : IdealCurve) : Curve := ⟨fun t => (Γ t).1,Γ.continuous.fst⟩

/-- A proper-ended simple arc on the explicit completed slit surface. -/
structure IdealArc (M : Marking) (D : Set ℂ) (Γ : IdealCurve) : Prop where
  on_surface : ∀ t, Γ t ∈ completion M
  first_end : Γ initial ∈ lowerEndingAtom M
  last_end : Γ terminal ∈ upperEndingAtom M
  inside : ∀ t ∈ parameterInterior, (Γ t).1 ∈ D \ M.slit
  simple : InjOn Γ parameterInterior

def curveHeight (M : Marking) (γ : Curve) (t : Parameter) : ℝ :=
  if t = initial then -Real.sqrt (radicand M (γ t)) else height M (γ t)

theorem curveHeight_continuous (M : Marking) (γ : Curve)
    (hlower : LowerBank γ) (hupper : UpperBank γ)
    (hlast : (γ terminal).im = 0)
    (havoid : ∀ t ∈ parameterInterior, γ t ∉ M.slit) :
    Continuous (curveHeight M γ) := by
  have hr : Continuous (fun t => Real.sqrt (radicand M (γ t))) :=
    ((radicand_continuous M).comp γ.continuous).sqrt
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht0 : t = initial
  · subst t
    obtain ⟨ε,hε,hεbank⟩ := hlower
    apply hr.neg.continuousAt.congr_of_eventuallyEq
    have he : ∀ᶠ u : Parameter in 𝓝 initial, (u:ℝ) < ε :=
      continuous_subtype_val.continuousAt.eventually (gt_mem_nhds hε)
    filter_upwards [he] with u hu
    by_cases hu0 : u = initial
    · simp [curveHeight,hu0]
    · have hup : 0 < (u:ℝ) := lt_of_le_of_ne u.2.1 (by
        intro h
        exact hu0 (Subtype.ext h.symm))
      simp [curveHeight,hu0,height,hεbank u hup hu]
  by_cases ht1 : t = terminal
  · subst t
    obtain ⟨ε,hε,hεbank⟩ := hupper
    let δ := min ε (1/2:ℝ)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    apply hr.continuousAt.congr_of_eventuallyEq
    have he : ∀ᶠ u : Parameter in 𝓝 terminal, 1-δ < (u:ℝ) :=
      continuous_subtype_val.continuousAt.eventually (lt_mem_nhds (by
        change 1-δ < 1
        linarith))
    filter_upwards [he] with u hu
    have hu0 : u ≠ initial := by
      intro h
      have hdle : δ ≤ 1/2 := min_le_right _ _
      simp only [h,initial] at hu
      linarith
    by_cases hu1 : u = terminal
    · simp [curveHeight,hu1,ht0,height,hlast]
    · have hup : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (by
        intro h
        exact hu1 (Subtype.ext h))
      have hui : 0 < (γ u).im := hεbank u (by
        have hdle : δ ≤ ε := min_le_left _ _
        linarith) hup
      simp [curveHeight,hu0,height,not_lt_of_ge hui.le]
  · have ht : t ∈ parameterInterior := by
      refine ⟨lt_of_le_of_ne t.2.1 ?_,lt_of_le_of_ne t.2.2 ?_⟩
      · intro h
        exact ht0 (Subtype.ext h.symm)
      · intro h
        exact ht1 (Subtype.ext h)
    have hc : ContinuousAt (height M) (γ t) :=
      (height_continuousOn M).continuousAt
        ((slit_closed M).isOpen_compl.mem_nhds (havoid t ht))
    apply (hc.comp γ.continuous.continuousAt).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.eventually_ne ht0] with u hu
    change u ≠ initial at hu
    simp [curveHeight,hu]

/-- Lifting uses the actual completion coordinate; physical traces are unchanged. -/
def liftCurve (M : Marking) (γ : Curve)
    (hlower : LowerBank γ) (hupper : UpperBank γ)
    (hlast : (γ terminal).im = 0)
    (havoid : ∀ t ∈ parameterInterior, γ t ∉ M.slit) : IdealCurve :=
  ⟨fun t => (γ t,curveHeight M γ t),
    γ.continuous.prodMk (curveHeight_continuous M γ hlower hupper hlast havoid)⟩

@[simp] theorem project_liftCurve (M : Marking) (γ : Curve)
    (hlower : LowerBank γ) (hupper : UpperBank γ)
    (hlast : (γ terminal).im = 0)
    (havoid : ∀ t ∈ parameterInterior, γ t ∉ M.slit) :
    projectCurve (liftCurve M γ hlower hupper hlast havoid) = γ := rfl

theorem liftCurve_idealArc {M : Marking} {D : Set ℂ} {γ : Curve}
    (hγ : ParentLeaf M D γ) :
    IdealArc M D (liftCurve M γ hγ.lower hγ.upper hγ.last_end.1 hγ.avoids) := by
  refine ⟨?_,?_,?_,fun t ht => ⟨hγ.inside t ht,hγ.avoids t ht⟩,?_⟩
  · intro t
    by_cases ht : t = initial
    · subst t
      change ((γ initial,curveHeight M γ initial) : ℂ × ℝ) ∈ completion M
      simp only [curveHeight]
      exact ⟨by simp [Real.sq_sqrt (radicand_nonneg M _)],by simp [hγ.first_end.1]⟩
    · change ((γ t,curveHeight M γ t) : ℂ × ℝ) ∈ completion M
      rw [curveHeight,if_neg ht]
      exact graph_mem_completion M (γ t)
  · refine ⟨?_,hγ.first_end,?_⟩
    · change ((γ initial,curveHeight M γ initial) : ℂ × ℝ) ∈ completion M
      simp only [curveHeight]
      exact ⟨by simp [Real.sq_sqrt (radicand_nonneg M _)],by simp [hγ.first_end.1]⟩
    · change curveHeight M γ initial < 0
      simp only [curveHeight]
      exact neg_neg_of_pos (Real.sqrt_pos.mpr (radicand_pos_on_ending_atom M hγ.first_end))
  · have he : terminal ≠ initial := by simp [terminal,initial]
    have hv : curveHeight M γ terminal = Real.sqrt (radicand M (γ terminal)) := by
      simp [curveHeight,he,height,hγ.last_end.1]
    refine ⟨?_,hγ.last_end,?_⟩
    · change ((γ terminal,curveHeight M γ terminal) : ℂ × ℝ) ∈ completion M
      rw [hv]
      exact ⟨Real.sq_sqrt (radicand_nonneg M _),by simp [hγ.last_end.1]⟩
    · change 0 < curveHeight M γ terminal
      rw [hv]
      exact Real.sqrt_pos.mpr (radicand_pos_on_ending_atom M hγ.last_end)
  · intro s hs t ht he
    exact hγ.simple hs ht (congrArg Prod.fst he)

theorem im_neg_of_lower_coordinate (M : Marking) {p : ℂ × ℝ}
    (hp : p ∈ completion M) (havoid : p.1 ∉ M.slit) (hv : p.2 < 0) : p.1.im < 0 := by
  have he := height_unique_off_slit M havoid hp
  by_contra hi
  rw [he,height,if_neg hi] at hv
  exact not_lt_of_ge (Real.sqrt_nonneg _) hv

theorem im_pos_of_upper_coordinate (M : Marking) {p : ℂ × ℝ}
    (hp : p ∈ completion M) (havoid : p.1 ∉ M.slit) (hv : 0 < p.2) : 0 < p.1.im := by
  have he := height_unique_off_slit M havoid hp
  by_contra hi
  have hi' : p.1.im ≤ 0 := le_of_not_gt hi
  rcases lt_or_eq_of_le hi' with hneg | heq
  · rw [he,height,if_pos hneg] at hv
    exact not_lt_of_ge (neg_nonpos.mpr (Real.sqrt_nonneg _)) hv
  · rw [he,height,radicand_zero_of_real_off_slit M havoid heq] at hv
    simp at hv

/-- Ideal-end continuity implies the physical lower-bank condition. -/
theorem IdealArc.project_lower {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : LowerBank (projectCurve Γ) := by
  have hn : {t : Parameter | (Γ t).2 < 0} ∈ 𝓝 initial :=
    Γ.continuous.snd.continuousAt.eventually (gt_mem_nhds hΓ.first_end.2.2)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro t ht0 htε
  have ht : t ∈ parameterInterior := ⟨ht0,lt_of_lt_of_le htε (min_le_right _ _)⟩
  have hdist : dist t initial < ε := by
    simpa [Subtype.dist_eq,initial,Real.dist_eq,abs_of_nonneg t.2.1] using
      (lt_of_lt_of_le htε (min_le_left ε 1))
  exact im_neg_of_lower_coordinate _ (hΓ.on_surface t) (hΓ.inside t ht).2 (hball hdist)

/-- Ideal-end continuity implies the physical upper-bank condition. -/
theorem IdealArc.project_upper {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : UpperBank (projectCurve Γ) := by
  have hn : {t : Parameter | 0 < (Γ t).2} ∈ 𝓝 terminal :=
    Γ.continuous.snd.continuousAt.eventually (lt_mem_nhds hΓ.last_end.2.2)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro t htε ht1
  have ht0 : 0 < (t:ℝ) := by linarith [min_le_right ε 1]
  have hdist : dist t terminal < ε := by
    rw [Subtype.dist_eq,Real.dist_eq]
    change |(t:ℝ)-1| < ε
    rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
    linarith [min_le_left ε 1]
  exact im_pos_of_upper_coordinate _ (hΓ.on_surface t)
    (hΓ.inside t ⟨ht0,ht1⟩).2 (hball hdist)

theorem IdealArc.project_simple {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) : Simple (projectCurve Γ) := by
  intro s hs t ht he
  apply hΓ.simple hs ht
  have hs' := height_unique_off_slit M (hΓ.inside s hs).2 (hΓ.on_surface s)
  have ht' := height_unique_off_slit M (hΓ.inside t ht).2 (hΓ.on_surface t)
  apply Prod.ext he
  change (Γ s).1 = (Γ t).1 at he
  exact hs'.trans ((congrArg (height M) he).trans ht'.symm)

/-- For the independently defined ideal arc, the only remaining parent
condition is the selected relative homotopy class. Endpoint and bank
semantics have already been proved by the completion topology. -/
theorem IdealArc.project_parentLeaf_iff {M : Marking} {D : Set ℂ} {Γ : IdealCurve}
    (hΓ : IdealArc M D Γ) :
    ParentLeaf M D (projectCurve Γ) ↔ LeftClass M (projectCurve Γ) := by
  refine ⟨fun h => h.left_class,fun h => ?_⟩
  exact ⟨hΓ.project_simple,hΓ.first_end.2.1,hΓ.last_end.2.1,
    hΓ.project_lower,hΓ.project_upper,
    fun t ht => (hΓ.inside t ht).1,fun t ht => (hΓ.inside t ht).2,h⟩

/-- Projection preserves the literal full trace, without a metric or
rectifiability replacement. -/
theorem projectCurve_trace (Γ : IdealCurve) :
    trace (projectCurve Γ) = Prod.fst '' range Γ := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Γ t,⟨t,rfl⟩,rfl⟩
  · rintro ⟨p,⟨t,rfl⟩,rfl⟩
    exact ⟨t,rfl⟩

theorem projectCurve_interiorTrace (Γ : IdealCurve) :
    interiorTrace (projectCurve Γ) = Prod.fst '' (Γ '' parameterInterior) := by
  rw [interiorTrace,← image_comp]
  rfl

end
end ParentWaveIdealBanks

