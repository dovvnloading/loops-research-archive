import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Trace and ideal endpoints do not determine A.1 subordination

Work on the full ideal annulus, in its ordinary continuous angular and
height coordinates. The result transports to an arbitrary actual ideal
annulus chart. The two paths have exactly the same interior point set
and both ideal endpoints; the cancellation of a loop in the ordered
path, not its geometric support, decides subordination.
-/

namespace KKLTraceSubordination

open Set Function
open scoped unitInterval Topology

noncomputable section

abbrev Ann := I × Circle
abbrev Curve (X : Type*) [TopologicalSpace X] := C(I, X)

def parameterInterior : Set I := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
def annInterior : Set Ann := {z | 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < 1}

def trace {X : Type*} [TopologicalSpace X] (γ : Curve X) : Set X :=
  γ '' parameterInterior

/-- Properness in a specified ideal completion, not simplicity. -/
def Proper {X : Type*} [TopologicalSpace X] (V : Set X) (γ : Curve X) : Prop :=
  γ 0 ∉ V ∧ γ 1 ∉ V ∧ ∀ t ∈ parameterInterior, γ t ∈ V

/-- Relative homotopy through paths in the same open physical surface. -/
def ProperRel {X : Type*} [TopologicalSpace X] (V : Set X)
    (γ η : Curve X) : Prop :=
  ∃ H : C(I × I, X),
    (∀ t, H (0,t) = γ t) ∧ (∀ t, H (1,t) = η t) ∧
    (∀ s, H (s,0) = γ 0) ∧ (∀ s, H (s,1) = γ 1) ∧
    ∀ s t, t ∈ parameterInterior → H (s,t) ∈ V

/-- The A.1 quantifier over every open neighborhood in the ideal closure. -/
def Subordinate {X : Type*} [TopologicalSpace X] (V B : Set X)
    (γ : Curve X) : Prop :=
  ∀ U : Set X, IsOpen U → B ⊆ U →
    ∃ η : Curve X, Proper V η ∧ range η ⊆ U ∧ ProperRel V γ η

def period : ℝ := 2 * Real.pi

private theorem period_pos : 0 < period := by
  unfold period
  positivity

private theorem circle_period : Circle.exp period = 1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_one]
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨1, ?_⟩
  simp [period]

private theorem circle_add_period (x : ℝ) : Circle.exp (x + period) = Circle.exp x := by
  rw [Circle.exp_add, circle_period, mul_one]

def clamp (x : ℝ) : ℝ := min 1 (max 0 x)
private theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  simp [clamp, max_eq_left h]
private theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  simp [clamp, max_eq_right (by linarith : 0 ≤ x), min_eq_left h]
private theorem clamp_of_mid {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    clamp x = x := by simp [clamp, max_eq_right h0, min_eq_right h1]

private theorem clamp_continuous : Continuous clamp := by
  unfold clamp
  fun_prop

def heightR (t : I) : ℝ := min (5*(t:ℝ)) (min 1 (5*(1-(t:ℝ)))) / 2
private theorem height_nonneg (t : I) : 0 ≤ heightR t := by
  unfold heightR
  exact div_nonneg (le_min (by linarith [t.property.1])
    (le_min (by norm_num) (by linarith [t.property.2]))) (by norm_num)
private theorem height_le_half (t : I) : heightR t ≤ 1/2 := by
  unfold heightR
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (min_le_right _ _).trans (min_le_left _ _)
private theorem height_pos (t : I) (ht : t ∈ parameterInterior) : 0 < heightR t := by
  unfold heightR
  exact div_pos (lt_min (by linarith [ht.1])
    (lt_min (by norm_num) (by linarith [ht.2]))) (by norm_num)
private theorem height_zero : heightR 0 = 0 := by norm_num [heightR]
private theorem height_one : heightR 1 = 0 := by norm_num [heightR]
private theorem height_plateau (t : I) (h0 : 1/5 ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 4/5) :
    heightR t = 1/2 := by
  unfold heightR
  rw [min_eq_left (by linarith : (1:ℝ) ≤ 5*(1-(t:ℝ))),
    min_eq_right (by linarith : (1:ℝ) ≤ 5*(t:ℝ))]
private theorem height_continuous : Continuous heightR := by
  unfold heightR
  fun_prop

def rise (t : I) : ℝ := clamp (5*(t:ℝ)-1)
def fall (t : I) : ℝ := clamp (5*(t:ℝ)-2)
def slide (t : I) : ℝ := clamp (5*(t:ℝ)-3)
def goodAngle (a b : ℝ) (t : I) : ℝ :=
  a + period*(rise t-fall t) + (b-a)*slide t
def badAngle (a b : ℝ) (t : I) : ℝ :=
  a + period*rise t + (b-a)*slide t

private theorem rise_continuous : Continuous rise := by
  unfold rise
  exact clamp_continuous.comp (by fun_prop)

private theorem fall_continuous : Continuous fall := by
  unfold fall
  exact clamp_continuous.comp (by fun_prop)

private theorem slide_continuous : Continuous slide := by
  unfold slide
  exact clamp_continuous.comp (by fun_prop)

private theorem goodAngle_continuous (a b : ℝ) : Continuous (goodAngle a b) := by
  unfold goodAngle
  exact (continuous_const.add (continuous_const.mul
    (rise_continuous.sub fall_continuous))).add
    (continuous_const.mul slide_continuous)

private theorem badAngle_continuous (a b : ℝ) : Continuous (badAngle a b) := by
  unfold badAngle
  exact (continuous_const.add (continuous_const.mul rise_continuous)).add
    (continuous_const.mul slide_continuous)

private theorem goodAngle_zero (a b : ℝ) : goodAngle a b 0 = a := by
  norm_num [goodAngle, rise, fall, slide, clamp]
private theorem goodAngle_one (a b : ℝ) : goodAngle a b 1 = b := by
  norm_num [goodAngle, rise, fall, slide, clamp] <;> ring
private theorem badAngle_zero (a b : ℝ) : badAngle a b 0 = a := by
  norm_num [badAngle, rise, slide, clamp]
private theorem badAngle_one (a b : ℝ) : badAngle a b 1 = b + period := by
  norm_num [badAngle, rise, slide, clamp] <;> ring

def liftHeight (t : I) : I := ⟨heightR t, height_nonneg t,
  (height_le_half t).trans (by norm_num)⟩

def makeCurve (angle : C(I,ℝ)) : Curve Ann :=
  ⟨fun t => (liftHeight t, Circle.exp (angle t)),
    (height_continuous.subtype_mk _).prodMk (Circle.exp.continuous.comp angle.continuous)⟩

def good (a b : ℝ) : Curve Ann :=
  makeCurve ⟨goodAngle a b,goodAngle_continuous a b⟩
def bad (a b : ℝ) : Curve Ann :=
  makeCurve ⟨badAngle a b,badAngle_continuous a b⟩

theorem witnesses_proper (a b : ℝ) : Proper annInterior (good a b) ∧ Proper annInterior (bad a b) := by
  have h (angle : C(I,ℝ)) : Proper annInterior (makeCurve angle) := by
    refine ⟨?_,?_,?_⟩
    · simp [annInterior, makeCurve, liftHeight, height_zero]
    · simp [annInterior, makeCurve, liftHeight, height_one]
    · intro t ht
      exact ⟨height_pos t ht, (height_le_half t).trans_lt (by norm_num)⟩
  exact ⟨h _,h _⟩

theorem witnesses_endpoints (a b : ℝ) :
    good a b 0 = bad a b 0 ∧ good a b 1 = bad a b 1 := by
  constructor
  · apply Prod.ext
    · rfl
    change Circle.exp (goodAngle a b 0) = Circle.exp (badAngle a b 0)
    rw [goodAngle_zero,badAngle_zero]
  · apply Prod.ext
    · rfl
    change Circle.exp (goodAngle a b 1) = Circle.exp (badAngle a b 1)
    rw [goodAngle_one,badAngle_one,circle_add_period]

private theorem witnesses_same_early (a b : ℝ) (t : I) (ht : (t:ℝ) ≤ 2/5) :
    good a b t = bad a b t := by
  apply Prod.ext
  · rfl
  change Circle.exp (goodAngle a b t) = Circle.exp (badAngle a b t)
  have hf : fall t = 0 := clamp_of_nonpos (by linarith)
  simp [goodAngle,badAngle,hf]

private theorem witnesses_same_late (a b : ℝ) (t : I) (ht : 3/5 ≤ (t:ℝ)) :
    good a b t = bad a b t := by
  apply Prod.ext
  · rfl
  change Circle.exp (goodAngle a b t) = Circle.exp (badAngle a b t)
  have hf : fall t = 1 := clamp_of_one_le (by linarith)
  have he : badAngle a b t = goodAngle a b t + period := by
    unfold goodAngle badAngle
    rw [hf]
    ring
  rw [he,circle_add_period]

private def returnTime (t : I) (h0 : 2/5 ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 3/5) : I :=
  ⟨4/5-(t:ℝ),by linarith,by linarith⟩

private theorem middle_good_matches_early_bad (a b : ℝ) (t : I)
    (h0 : 2/5 ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 3/5) :
    good a b t = bad a b (returnTime t h0 h1) := by
  let s := returnTime t h0 h1
  have hs : (s:ℝ) = 4/5-(t:ℝ) := rfl
  have hs0 : 1/5 ≤ (s:ℝ) := by linarith
  have hs1 : (s:ℝ) ≤ 2/5 := by linarith
  have hrt : rise t = 1 := clamp_of_one_le (by linarith)
  have hft : fall t = 5*(t:ℝ)-2 :=
    clamp_of_mid (by linarith) (by linarith)
  have hst : slide t = 0 := clamp_of_nonpos (by linarith)
  have hrs : rise s = 5*(s:ℝ)-1 :=
    clamp_of_mid (by linarith) (by linarith)
  have hss : slide s = 0 := clamp_of_nonpos (by linarith)
  change good a b t = bad a b s
  apply Prod.ext
  · apply Subtype.ext
    change heightR t = heightR s
    rw [height_plateau t (by linarith) (by linarith),
      height_plateau s hs0 (by linarith)]
  · change Circle.exp (goodAngle a b t) = Circle.exp (badAngle a b s)
    congr 1
    unfold goodAngle badAngle
    rw [hrt,hft,hst,hrs,hss,hs]
    ring

private def loopEnd : I := ⟨2/5,by norm_num,by norm_num⟩

private theorem middle_bad_matches_loop_end (a b : ℝ) (t : I)
    (h0 : 2/5 ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 3/5) :
    bad a b t = good a b loopEnd := by
  rw [witnesses_same_early a b loopEnd (by norm_num [loopEnd])]
  apply Prod.ext
  · apply Subtype.ext
    change heightR t = heightR loopEnd
    rw [height_plateau t (by linarith) (by linarith),
      height_plateau loopEnd (by norm_num [loopEnd]) (by norm_num [loopEnd])]
  · change Circle.exp (badAngle a b t) = Circle.exp (badAngle a b loopEnd)
    have hrt : rise t = 1 := clamp_of_one_le (by linarith)
    have hst : slide t = 0 := clamp_of_nonpos (by linarith)
    unfold badAngle
    rw [hrt,hst]
    norm_num [rise,slide,clamp,loopEnd]

/-- Equality of the actual open geometric traces, not merely endpoints,
finite samples, or equality after projection to a component label. -/
theorem witnesses_trace_eq (a b : ℝ) : trace (good a b) = trace (bad a b) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases he : (t:ℝ) ≤ 2/5
    · exact ⟨t,ht,(witnesses_same_early a b t he).symm⟩
    by_cases hl : 3/5 ≤ (t:ℝ)
    · exact ⟨t,ht,(witnesses_same_late a b t hl).symm⟩
    have h0 : 2/5 ≤ (t:ℝ) := le_of_not_ge he
    have h1 : (t:ℝ) ≤ 3/5 := le_of_not_ge hl
    refine ⟨returnTime t h0 h1,?_,(middle_good_matches_early_bad a b t h0 h1).symm⟩
    change 0 < 4/5-(t:ℝ) ∧ 4/5-(t:ℝ) < 1
    constructor <;> linarith
  · rintro ⟨t,ht,rfl⟩
    by_cases he : (t:ℝ) ≤ 2/5
    · exact ⟨t,ht,witnesses_same_early a b t he⟩
    by_cases hl : 3/5 ≤ (t:ℝ)
    · exact ⟨t,ht,witnesses_same_late a b t hl⟩
    exact ⟨loopEnd,by change (0:ℝ) < 2/5 ∧ (2/5:ℝ) < 1; norm_num,
      (middle_bad_matches_loop_end a b t (le_of_not_ge he) (le_of_not_ge hl)).symm⟩

def angleLine (a b : ℝ) (t : I) : ℝ := a+(b-a)*(t:ℝ)

/-- A continuous family of narrow collar paths, including the limiting
ideal boundary path at d=0. -/
def collar (a b : ℝ) (d : I) (t : I) : Ann :=
  (⟨(d:ℝ)*heightR t, mul_nonneg d.property.1 (height_nonneg t),
     by nlinarith [d.property.2,height_nonneg t,height_le_half t,
       mul_nonneg (sub_nonneg.mpr d.property.2) (height_nonneg t)]⟩,
    Circle.exp (angleLine a b t))

private theorem collar_continuous (a b : ℝ) :
    Continuous (fun p : I × I => collar a b p.1 p.2) := by
  apply Continuous.prodMk
  · exact (((continuous_subtype_val.comp continuous_fst).mul
      (height_continuous.comp continuous_snd)).subtype_mk _)
  · apply Circle.exp.continuous.comp
    unfold angleLine
    fun_prop

private def collarCurve (a b : ℝ) (d : I) : Curve Ann :=
  ⟨collar a b d, (collar_continuous a b).comp (continuous_const.prodMk continuous_id)⟩

private theorem collar_proper (a b : ℝ) (d : I) (hd : 0 < (d:ℝ)) :
    Proper annInterior (collarCurve a b d) := by
  refine ⟨?_,?_,?_⟩
  · simp [annInterior,collarCurve,collar,height_zero]
  · simp [annInterior,collarCurve,collar,height_one]
  · intro t ht
    change 0 < (d:ℝ)*heightR t ∧ (d:ℝ)*heightR t < 1
    refine ⟨mul_pos hd (height_pos t ht),?_⟩
    have hle := mul_le_of_le_one_left (height_nonneg t) d.property.2
    exact (hle.trans (height_le_half t)).trans_lt (by norm_num)

private def shrinkHomotopy (a b : ℝ) (d : I) (s t : I) : Ann :=
  (⟨(1-(s:ℝ))*heightR t+(s:ℝ)*((d:ℝ)*heightR t),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (height_nonneg t))
      (mul_nonneg s.property.1 (mul_nonneg d.property.1 (height_nonneg t))),
    by
      have hh := height_nonneg t
      have hle := mul_le_of_le_one_left hh d.property.2
      have hh' := mul_le_mul_of_nonneg_left hle s.property.1
      nlinarith [height_le_half t]⟩,
    Circle.exp ((1-(s:ℝ))*goodAngle a b t+(s:ℝ)*angleLine a b t))

private theorem shrink_continuous (a b : ℝ) (d : I) :
    Continuous (fun p : I × I => shrinkHomotopy a b d p.1 p.2) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (height_continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.mul (height_continuous.comp continuous_snd)))
  · apply Circle.exp.continuous.comp
    unfold angleLine
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((goodAngle_continuous a b).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (by fun_prop))

private theorem shrink_rel (a b : ℝ) (d : I) (hd : 0 < (d:ℝ)) :
    ProperRel annInterior (good a b) (collarCurve a b d) := by
  refine ⟨⟨fun p => shrinkHomotopy a b d p.1 p.2,shrink_continuous a b d⟩,?_,?_,?_,?_,?_⟩
  · intro t
    apply Prod.ext
    · apply Subtype.ext
      simp [shrinkHomotopy,good,makeCurve,liftHeight]
    · simp [shrinkHomotopy,good,makeCurve]
  · intro t
    apply Prod.ext
    · apply Subtype.ext
      simp [shrinkHomotopy,collarCurve,collar]
    · simp [shrinkHomotopy,collarCurve,collar]
  · intro s
    apply Prod.ext
    · apply Subtype.ext
      simp [shrinkHomotopy,good,makeCurve,liftHeight,height_zero]
    · change Circle.exp ((1-(s:ℝ))*goodAngle a b 0+(s:ℝ)*angleLine a b 0) =
        Circle.exp (goodAngle a b 0)
      rw [goodAngle_zero]
      congr 1
      simp [angleLine]
      ring
  · intro s
    apply Prod.ext
    · apply Subtype.ext
      simp [shrinkHomotopy,good,makeCurve,liftHeight,height_one]
    · change Circle.exp ((1-(s:ℝ))*goodAngle a b 1+(s:ℝ)*angleLine a b 1) =
        Circle.exp (goodAngle a b 1)
      rw [goodAngle_one]
      congr 1
      simp [angleLine]
      ring
  · intro s t ht
    change 0 < (1-(s:ℝ))*heightR t+(s:ℝ)*((d:ℝ)*heightR t) ∧
      (1-(s:ℝ))*heightR t+(s:ℝ)*((d:ℝ)*heightR t) < 1
    have hh := height_pos t ht
    have hh' := mul_pos hd hh
    have hle := mul_le_of_le_one_left hh.le d.property.2
    have hle' := mul_le_mul_of_nonneg_left hle s.property.1
    constructor
    · by_cases hs : (s:ℝ) = 0
      · rw [hs]; simpa using hh
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr s.property.2) hh.le)
          (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) hh')
    · nlinarith [height_le_half t]

/-- The forward/reverse loop cancels within proper relative homotopy.
The representative can be moved into every neighborhood of the ideal
arc, not just one preselected collar. -/
theorem good_subordinate (a b : ℝ) (B : Set Ann)
    (hB : ∀ t : I, collar a b 0 t ∈ B) : Subordinate annInterior B (good a b) := by
  intro U hU hBU
  let W : Set (I × I) := (fun p : I × I => collar a b p.1 p.2) ⁻¹' U
  have hW : IsOpen W := hU.preimage (collar_continuous a b)
  have hsub : ({0} : Set I) ×ˢ (univ : Set I) ⊆ W := by
    rintro ⟨s,t⟩ ⟨hs,_⟩
    have hzero : s = 0 := hs
    subst s
    exact hBU (hB t)
  obtain ⟨N,M,hN,_,hz,hM,hNM⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:I))) isCompact_univ hW hsub
  have h0N : (0:I) ∈ N := hz (by simp)
  have hpos : ∃ d ∈ N, 0 < (d:ℝ) := by
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hN 0 h0N
    let d : I := ⟨min (ε/2) (1/2),by positivity,
      (min_le_right _ _).trans (by norm_num)⟩
    have hd : 0 < (d:ℝ) := lt_min (by positivity) (by norm_num)
    refine ⟨d,hball ?_,hd⟩
    change dist d (0:I) < ε
    change dist (d:ℝ) (0:ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨d,hdN,hd⟩ := hpos
  refine ⟨collarCurve a b d,collar_proper a b d hd,?_,shrink_rel a b d hd⟩
  rintro _ ⟨t,rfl⟩
  have hpair : (d,t) ∈ N ×ˢ M := ⟨hdN,hM (mem_univ t)⟩
  exact hNM hpair

private def angularMap : C(Ann,{z : ℂ // z ≠ 0}) :=
  ⟨fun z => ⟨(z.2 : ℂ),Circle.coe_ne_zero z.2⟩,
    (continuous_subtype_val.comp continuous_snd).subtype_mk _⟩

private def expCover : ℂ → {z : ℂ // z ≠ 0} :=
  fun z => ⟨Complex.exp z,Complex.exp_ne_zero z⟩

def cutOpen : Set Ann :=
  {z | (z.2 : ℂ) ∈ Complex.slitPlane}

private theorem cut_isOpen : IsOpen cutOpen :=
  Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp continuous_snd)

private theorem projected_homotopy {γ η : Curve Ann}
    (h : ProperRel annInterior γ η) :
    (angularMap.comp γ).HomotopicRel (angularMap.comp η) ({0,1} : Set I) := by
  obtain ⟨H,h0,h1,hs,ht,_⟩ := h
  refine ⟨{ toContinuousMap := angularMap.comp H
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    change angularMap (H (0,t)) = angularMap (γ t)
    rw [h0]
  · intro t
    change angularMap (H (1,t)) = angularMap (η t)
    rw [h1]
  · intro s t ht'
    have he : t = 0 ∨ t = 1 := by simpa using ht'
    rcases he with rfl | rfl
    · change angularMap (H (s,0)) = angularMap (γ 0)
      rw [hs]
    · change angularMap (H (s,1)) = angularMap (γ 1)
      rw [ht]

/-- Even permitting all continuous proper-path homotopies (not merely
simple representatives), a path with the extra turn cannot move into
an ideal neighborhood missing the cut. -/
theorem bad_not_subordinate (a b : ℝ) (B : Set Ann)
    (ha : -Real.pi < a ∧ a < Real.pi)
    (hb : -Real.pi < b ∧ b < Real.pi)
    (hB : B ⊆ cutOpen) : ¬ Subordinate annInterior B (bad a b) := by
  intro h
  obtain ⟨η,_,hη,hrel⟩ := h cutOpen cut_isOpen hB
  let g : Curve {z : ℂ // z ≠ 0} := angularMap.comp (bad a b)
  let v : Curve {z : ℂ // z ≠ 0} := angularMap.comp η
  have hhom : g.HomotopicRel v ({0,1} : Set I) := projected_homotopy hrel
  let L : C(I,ℂ) := ⟨fun t => (badAngle a b t : ℂ)*Complex.I,by
    exact (Complex.continuous_ofReal.comp (badAngle_continuous a b)).mul continuous_const⟩
  let M : C(I,ℂ) := ⟨fun t => Complex.log ((η t).2 : ℂ),by
    apply Continuous.clog (continuous_subtype_val.comp η.continuous.snd)
    intro t
    exact hη ⟨t,rfl⟩⟩
  have hL : expCover ∘ L = g := by
    funext t
    apply Subtype.ext
    rfl
  have hM : expCover ∘ M = v := by
    funext t
    apply Subtype.ext
    change Complex.exp (Complex.log ((η t).2 : ℂ)) = ((η t).2 : ℂ)
    exact Complex.exp_log (Circle.coe_ne_zero _)
  obtain ⟨H,_,h1,hs,ht,_⟩ := hrel
  have hη0 : η 0 = bad a b 0 := (h1 0).symm.trans (hs 1)
  have hη1 : η 1 = bad a b 1 := (h1 1).symm.trans (ht 1)
  have hlog (x : ℝ) (hx : -Real.pi < x ∧ x < Real.pi) :
      Complex.log (Circle.exp x : ℂ) = (x:ℂ)*Complex.I := by
    rw [Circle.coe_exp]
    apply Complex.log_exp
    · simpa [Complex.mul_im] using hx.1
    · simpa [Complex.mul_im] using hx.2.le
  have hL0 : L 0 = (a:ℂ)*Complex.I := by
    change (badAngle a b 0 : ℂ)*Complex.I = _
    rw [badAngle_zero]
  have hL1 : L 1 = ((b+period:ℝ):ℂ)*Complex.I := by
    change (badAngle a b 1 : ℂ)*Complex.I = _
    rw [badAngle_one]
  have hM0 : M 0 = (a:ℂ)*Complex.I := by
    change Complex.log ((η 0).2 : ℂ) = _
    rw [hη0]
    change Complex.log (Circle.exp (badAngle a b 0) : ℂ) = _
    rw [badAngle_zero]
    exact hlog a ha
  have hM1 : M 1 = (b:ℂ)*Complex.I := by
    change Complex.log ((η 1).2 : ℂ) = _
    rw [hη1]
    change Complex.log (Circle.exp (badAngle a b 1) : ℂ) = _
    rw [badAngle_one,circle_add_period]
    exact hlog b hb
  have cov : IsCoveringMap expCover := Complex.isCoveringMap_exp
  have hrelLift : L.HomotopicRel M ({0,1} : Set I) := by
    obtain ⟨F⟩ := hhom
    exact ⟨cov.liftHomotopyRel F ⟨0,by simp,hL0.trans hM0.symm⟩ hL hM⟩
  have he := hrelLift.fst_eq_snd (show (1:I) ∈ ({0,1} : Set I) by simp)
  rw [hL1,hM1] at he
  have hi := congrArg Complex.im he
  simp at hi
  linarith [period_pos]

/-- The exact logical obstruction to compressing A.1 through a record
containing only the geometric trace and the ordered endpoints. -/
theorem no_trace_endpoint_classifier (a b : ℝ) (B : Set Ann)
    (ha : -Real.pi < a ∧ a < Real.pi)
    (hb : -Real.pi < b ∧ b < Real.pi)
    (hB : ∀ t : I, collar a b 0 t ∈ B) (hcut : B ⊆ cutOpen) :
    ¬ ∃ classify : Set Ann → Ann → Ann → Prop,
      ∀ γ : Curve Ann, Proper annInterior γ →
        (classify (trace γ) (γ 0) (γ 1) ↔ Subordinate annInterior B γ) := by
  rintro ⟨classify,hclass⟩
  obtain ⟨hp,hq⟩ := witnesses_proper a b
  obtain ⟨h0,h1⟩ := witnesses_endpoints a b
  have hg := (hclass (good a b) hp).mpr (good_subordinate a b B hB)
  rw [witnesses_trace_eq a b,h0,h1] at hg
  exact bad_not_subordinate a b B ha hb hcut ((hclass (bad a b) hq).mp hg)


/-- The actual A.3.2 all-trace-contained proper-path relation. -/
def restrictionFamily {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (iota : Y → X) (V : Set Y) (γ : Curve X) : Set (Curve Y) :=
  {δ | Proper V δ ∧ trace δ ⊆ iota ⁻¹' trace γ}

theorem restriction_eq_of_trace_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (iota : Y → X) (V : Set Y)
    {γ η : Curve X} (h : trace γ = trace η) :
    restrictionFamily iota V γ = restrictionFamily iota V η := by
  unfold restrictionFamily
  rw [h]

/-- Push an actual continuous path through a chart of the ideal closure. -/
def chartPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (γ : Curve X) : Curve Y :=
  ⟨fun t => e (γ t),e.continuous.comp γ.continuous⟩

private theorem chart_trace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (γ : Curve X) : trace (chartPath e γ) = e '' trace γ := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨γ t,⟨t,ht,rfl⟩,rfl⟩
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩

private theorem chart_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V : Set X) (γ : Curve X) (h : Proper V γ) :
    Proper (e '' V) (chartPath e γ) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    exact h.1 (e.injective he ▸ hx)
  · rintro ⟨x,hx,he⟩
    exact h.2.1 (e.injective he ▸ hx)
  · intro t ht
    exact ⟨γ t,h.2.2 t ht,rfl⟩

private theorem chart_rel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V : Set X) (γ η : Curve X) (h : ProperRel V γ η) :
    ProperRel (e '' V) (chartPath e γ) (chartPath e η) := by
  obtain ⟨H,h0,h1,hs,ht,hV⟩ := h
  refine ⟨⟨fun p => e (H p),e.continuous.comp H.continuous⟩,?_,?_,?_,?_,?_⟩
  · intro t
    exact congrArg e (h0 t)
  · intro t
    exact congrArg e (h1 t)
  · intro s
    exact congrArg e (hs s)
  · intro s
    exact congrArg e (ht s)
  · intro s t h
    exact ⟨H (s,t),hV s t h,rfl⟩

private theorem chart_subordinate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V B : Set X) (γ : Curve X) (h : Subordinate V B γ) :
    Subordinate (e '' V) (e '' B) (chartPath e γ) := by
  intro U hU hBU
  have hsub : B ⊆ e ⁻¹' U := fun x hx => hBU ⟨x,hx,rfl⟩
  obtain ⟨η,hp,hη,hrel⟩ := h (e ⁻¹' U) (hU.preimage e.continuous) hsub
  refine ⟨chartPath e η,chart_proper e V η hp,?_,chart_rel e V γ η hrel⟩
  rintro _ ⟨t,rfl⟩
  exact hη ⟨t,rfl⟩

private theorem chart_symm_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (γ : Curve X) : chartPath e.symm (chartPath e γ) = γ := by
  ext t
  exact e.symm_apply_apply (γ t)

/-- Subordination is preserved AND reflected on the entire actual ideal
completion, not merely on a finite marking or a sampled set of paths. -/
theorem chart_subordinate_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V B : Set X) (γ : Curve X) :
    Subordinate (e '' V) (e '' B) (chartPath e γ) ↔ Subordinate V B γ := by
  constructor
  · intro h
    have h' := chart_subordinate e.symm (e '' V) (e '' B) (chartPath e γ) h
    have hV : e.symm '' (e '' V) = V := by
      rw [Set.image_image]
      ext x
      simp
    have hB : e.symm '' (e '' B) = B := by
      rw [Set.image_image]
      ext x
      simp
    rwa [hV,hB,chart_symm_path] at h'
  · exact chart_subordinate e V B γ

/-- On any supplied actual ideal annular chart, even retaining the complete
geometric source restriction family, as a set of proper paths, cannot
repair a trace-and-endpoint classifier. The source map is arbitrary. -/
theorem no_chart_classifier_with_restriction
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Ann ≃ₜ X) (iota : Y → X) (Vsource : Set Y)
    (a b : ℝ) (B : Set Ann)
    (ha : -Real.pi < a ∧ a < Real.pi) (hb : -Real.pi < b ∧ b < Real.pi)
    (hB : ∀ t : I, collar a b 0 t ∈ B) (hcut : B ⊆ cutOpen) :
    ¬ ∃ classify : Set X → X → X → Set (Curve Y) → Prop,
      ∀ γ : Curve X, Proper (e '' annInterior) γ →
        (classify (trace γ) (γ 0) (γ 1) (restrictionFamily iota Vsource γ) ↔
          Subordinate (e '' annInterior) (e '' B) γ) := by
  rintro ⟨classify,hclass⟩
  let g := chartPath e (good a b)
  let v := chartPath e (bad a b)
  obtain ⟨hp,hq⟩ := witnesses_proper a b
  have hpg : Proper (e '' annInterior) g := chart_proper e _ _ hp
  have hpv : Proper (e '' annInterior) v := chart_proper e _ _ hq
  have htr : trace g = trace v := by
    change trace (chartPath e (good a b)) = trace (chartPath e (bad a b))
    rw [chart_trace,chart_trace,witnesses_trace_eq]
  have hends := witnesses_endpoints a b
  have h0 : g 0 = v 0 := congrArg e hends.1
  have h1 : g 1 = v 1 := congrArg e hends.2
  have hrestr := restriction_eq_of_trace_eq iota Vsource htr
  have hsub : Subordinate (e '' annInterior) (e '' B) g :=
    (chart_subordinate_iff e _ _ _).mpr (good_subordinate a b B hB)
  have h := (hclass g hpg).mpr hsub
  rw [htr,h0,h1,hrestr] at h
  exact bad_not_subordinate a b B ha hb hcut
    ((chart_subordinate_iff e _ _ _).mp ((hclass v hpv).mp h))

end
end KKLTraceSubordination
