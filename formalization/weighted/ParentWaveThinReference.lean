import ParentWaveHomotopyBanks
import ParentWaveIdealBanks

/-!
# Arbitrarily thin representatives of the physical left class

The reference family contracts to the marked boundary arc through the
left slit tip. Positive parameters are simple lower-to-upper parent
references with the original endpoints, and any other left reference is
joined to them by a literal endpoint-fixed slit-avoiding homotopy.
-/

namespace ParentWaveThinReference

open Set Function MarkedSlitTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A tent-shaped real coordinate with the left tip shifted by `δ`. -/
def realCoordinate (a x y δ t : ℝ) : ℝ :=
  max (1-2*t) 0 * x + max (2*t-1) 0 * y + (1-|2*t-1|)*(a-δ)

/-- The imaginary coordinate has the prescribed two bank signs. -/
def imaginaryCoordinate (δ t : ℝ) : ℝ := δ*t*(1-t)*(2*t-1)

def reference (a x y δ : ℝ) : Curve :=
  ⟨fun t => ⟨realCoordinate a x y δ t,imaginaryCoordinate δ t⟩,by
    have h : Continuous (fun t : Parameter =>
        (realCoordinate a x y δ t : ℂ) + (imaginaryCoordinate δ t : ℂ)*Complex.I) := by
      unfold realCoordinate imaginaryCoordinate
      fun_prop
    convert h using 1
    funext t
    apply Complex.ext <;> simp⟩

@[simp] theorem reference_initial (a x y δ : ℝ) : reference a x y δ initial = (x:ℂ) := by
  apply Complex.ext <;> simp [reference,realCoordinate,imaginaryCoordinate,initial]

@[simp] theorem reference_terminal (a x y δ : ℝ) : reference a x y δ terminal = (y:ℂ) := by
  apply Complex.ext <;> norm_num [reference,realCoordinate,imaginaryCoordinate,terminal]

@[simp] theorem reference_middle (a x y δ : ℝ) : reference a x y δ middle = ((a-δ:ℝ):ℂ) := by
  apply Complex.ext <;> norm_num [reference,realCoordinate,imaginaryCoordinate,middle]

theorem realCoordinate_of_le {a x y δ t : ℝ} (ht : t ≤ 1/2) :
    realCoordinate a x y δ t = (1-2*t)*x + 2*t*(a-δ) := by
  have h1 : 0 ≤ 1-2*t := by linarith
  have h2 : 2*t-1 ≤ 0 := by linarith
  simp only [realCoordinate,max_eq_left h1,max_eq_right h2,zero_mul,add_zero,abs_of_nonpos h2]
  ring

theorem realCoordinate_of_ge {a x y δ t : ℝ} (ht : 1/2 ≤ t) :
    realCoordinate a x y δ t = (2*t-1)*y + (2-2*t)*(a-δ) := by
  have h1 : 1-2*t ≤ 0 := by linarith
  have h2 : 0 ≤ 2*t-1 := by linarith
  simp only [realCoordinate,max_eq_right h1,max_eq_left h2,zero_mul,zero_add,abs_of_nonneg h2]
  ring

theorem reference_below {a x y δ : ℝ} (hδ : 0 < δ) (t : Parameter)
    (ht0 : 0 < (t:ℝ)) (htm : (t:ℝ) < 1/2) : (reference a x y δ t).im < 0 := by
  change δ*(t:ℝ)*(1-(t:ℝ))*(2*(t:ℝ)-1) < 0
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hδ ht0) (by linarith)) (by linarith)

theorem reference_above {a x y δ : ℝ} (hδ : 0 < δ) (t : Parameter)
    (htm : 1/2 < (t:ℝ)) (ht1 : (t:ℝ) < 1) : 0 < (reference a x y δ t).im := by
  change 0 < δ*(t:ℝ)*(1-(t:ℝ))*(2*(t:ℝ)-1)
  exact mul_pos (mul_pos (mul_pos hδ (by linarith)) (by linarith)) (by linarith)

/-- Positive members are simple on their full parameter interval whenever
both original endpoints lie to the right of the slit tip. -/
theorem reference_simple {a x y δ : ℝ} (hx : a < x) (hy : a < y) (hδ : 0 < δ) :
    Simple (reference a x y δ) := by
  intro s hs t ht he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  by_cases hslo : (s:ℝ) ≤ 1/2
  · by_cases htlo : (t:ℝ) ≤ 1/2
    · change realCoordinate a x y δ s = realCoordinate a x y δ t at hre
      rw [realCoordinate_of_le hslo,realCoordinate_of_le htlo] at hre
      apply Subtype.ext
      nlinarith
    · have hthi : 1/2 < (t:ℝ) := lt_of_not_ge htlo
      have hpos := reference_above (a:=a) (x:=x) (y:=y) hδ t hthi ht.2
      rcases lt_or_eq_of_le hslo with hsl | hsm
      · have hneg := reference_below (a:=a) (x:=x) (y:=y) hδ s hs.1 hsl
        linarith
      · have hsm' : s = middle := Subtype.ext hsm
        rw [hsm',reference_middle] at him
        simp only [Complex.ofReal_im] at him
        linarith
  · have hshi : 1/2 < (s:ℝ) := lt_of_not_ge hslo
    by_cases htlo : (t:ℝ) ≤ 1/2
    · have hpos := reference_above (a:=a) (x:=x) (y:=y) hδ s hshi hs.2
      rcases lt_or_eq_of_le htlo with htl | htm
      · have hneg := reference_below (a:=a) (x:=x) (y:=y) hδ t ht.1 htl
        linarith
      · have htm' : t = middle := Subtype.ext htm
        rw [htm',reference_middle] at him
        simp only [Complex.ofReal_im] at him
        linarith
    · change realCoordinate a x y δ s = realCoordinate a x y δ t at hre
      rw [realCoordinate_of_ge hshi.le,realCoordinate_of_ge (lt_of_not_ge htlo).le] at hre
      apply Subtype.ext
      nlinarith

/-- This is the original concrete left-reference predicate, with no
new class or model substituted for it. -/
theorem reference_leftReference {a x y δ : ℝ} (hx : a < x) (hy : a < y) (hδ : 0 < δ) :
    LeftReference a (reference a x y δ) := by
  refine ⟨reference_simple hx hy hδ,reference_below hδ,?_,?_,reference_above hδ⟩
  · simp only [reference_middle,Complex.ofReal_re]
    linarith
  · simp


theorem affine_lt {x y c s : ℝ} (hx : x < c) (hy : y < c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (1-s)*x+s*y < c := by
  by_cases hs : s = 0
  · simpa [hs] using hx
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
  have hfirst : (1-s)*(x-c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (sub_nonpos.mpr hx.le)
  have hlast : s*(y-c) < 0 := mul_neg_of_pos_of_neg hsp (sub_neg.mpr hy)
  nlinarith

/-- The concrete left-reference region is convex separately below the
slit, at its left crossing, and above the slit. Thus any two such
references with the same endpoints have a literal relative slit homotopy. -/
theorem leftReference_relSlitHomotopy {M : Marking} {γ η : Curve}
    (hγ : LeftReference M.left γ) (hη : LeftReference M.left η)
    (h0 : γ initial = η initial) (h1 : γ terminal = η terminal) :
    RelSlitHomotopy M γ η := by
  let F : C(Parameter × Parameter, ℂ) :=
    ⟨fun p => (1-(p.1:ℝ):ℝ)*γ p.2 + (p.1:ℝ)*η p.2, by fun_prop⟩
  have hre (s t : Parameter) : (F (s,t)).re =
      (1-(s:ℝ))*(γ t).re+(s:ℝ)*(η t).re := by
    simp [F,Complex.mul_re]
  have him (s t : Parameter) : (F (s,t)).im =
      (1-(s:ℝ))*(γ t).im+(s:ℝ)*(η t).im := by
    simp [F,Complex.mul_im]
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro t
    simp [F,initial]
  · intro t
    simp [F,terminal]
  · intro s
    simp only [F,ContinuousMap.coe_mk,← h0]
    push_cast
    ring
  · intro s
    simp only [F,ContinuousMap.coe_mk,← h1]
    push_cast
    ring
  · intro s t ht hslit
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
      nlinarith [hslit.1]


/-- The open ideal boundary arc passing through the left slit tip. The
ambient product topology and the algebraic completion define it without
referring to physical homotopy classes. -/
def leftBase (M : Marking) : Set (ℂ × ℝ) :=
  {p | p ∈ ParentWaveIdealBanks.completion M ∧ p.1.im = 0 ∧
    M.left ≤ p.1.re ∧ p.1.re < M.second}

/-- The depth and path parameters vary jointly continuously. -/
theorem reference_joint_continuous (a x y : ℝ) :
    Continuous (fun p : Parameter × Parameter => reference a x y (p.1:ℝ) p.2) := by
  have h : Continuous (fun p : Parameter × Parameter =>
      (realCoordinate a x y p.1 p.2 : ℂ) +
        (imaginaryCoordinate p.1 p.2 : ℂ)*Complex.I) := by
    unfold realCoordinate imaginaryCoordinate
    fun_prop
  convert h using 1
  funext p
  apply Complex.ext <;> simp [reference]

/-- A literal left reference cannot meet the slit at an interior time. -/
theorem leftReference_avoids {M : Marking} {γ : Curve}
    (hγ : LeftReference M.left γ) (t : Parameter) (ht : t ∈ parameterInterior) :
    γ t ∉ M.slit := by
  intro hslit
  rcases lt_trichotomy (t:ℝ) (1/2) with h | h | h
  · exact (ne_of_lt (hγ.below t ht.1 h)) hslit.1
  · have htm : t = middle := Subtype.ext h
    exact (not_le_of_gt hγ.crossing_re) (htm ▸ hslit.2.1)
  · exact (ne_of_gt (hγ.above t h ht.2)) hslit.1

/-- Positive-depth references are canonical parent leaves with the
specified original endpoint atoms. -/
theorem reference_parentLeaf (M : Marking) {x y δ : ℝ}
    (hx : x ∈ Ioo M.first M.second) (hy : y ∈ Ioo M.first M.second)
    (hδ : 0 < δ) : ParentLeaf M univ (reference M.left x y δ) := by
  have href := reference_leftReference (M.left_lt_first.trans hx.1)
    (M.left_lt_first.trans hy.1) hδ
  refine ⟨href.simple,?_,?_,?_,?_,fun _ _ => mem_univ _,
    leftReference_avoids href,?_⟩
  · simpa [Marking.ends] using And.intro (show (0:ℝ)=0 from rfl) hx
  · simpa [Marking.ends] using And.intro (show (0:ℝ)=0 from rfl) hy
  · exact ⟨1/2,by norm_num,href.below⟩
  · exact ⟨1/2,by norm_num,fun t ht ht1 => href.above t (by linarith) ht1⟩
  · exact ⟨_,href,leftReference_relSlitHomotopy href href rfl rfl⟩

end
end ParentWaveThinReference
