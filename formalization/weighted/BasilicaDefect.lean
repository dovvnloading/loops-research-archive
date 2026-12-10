import PersistenceDefects

/-!
# The basilica-root quadratic obstruction ceiling

The algebraic tangency calculation is uniform and asymptotically sharp
for the chosen two component boundaries. The classical parameter-ray
separation and attracting-component identification are stated as explicit
hypotheses; they are not hidden in the type of a model.
-/
namespace LoopsBasilicaDefect

open Set Metric
open LoopsPersistentParameterJoins LoopsPersistentDiskGraph
open LoopsRationalParameterGrid LoopsPersistenceDefects

noncomputable section

def root : ℂ := ⟨-3/4,0⟩
def alpha (e : ℝ) : ℝ := 1/2+e
def beta (e : ℝ) : ℝ := 2+e

def multiplier (e t : ℝ) : ℂ := ⟨-1+alpha e*t^2,t⟩

def multiplierImage (l : ℂ) : ℂ := l*(1/2)-l^2*(1/4)

def rightPoint (e t : ℝ) : ℂ :=
  ⟨-3/4+(alpha e+1/4)*t^2-(alpha e)^2/4*t^4,
    t-alpha e/2*t^3⟩

def leftPoint (e t : ℝ) : ℂ :=
  ⟨-3/4-beta e*t^2,t-alpha e/2*t^3⟩

theorem cardioid_formula (e t : ℝ) :
    rightPoint e t = multiplierImage (multiplier e t) := by
  apply Complex.ext <;>
    simp [rightPoint,multiplierImage,multiplier,pow_two,Complex.mul_re,
      Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

/-- With two rational interior margins, both parameter arcs approach the
root through their respective attracting components. -/
theorem multiplier_inside (e t : ℝ) (he : 0 < e) (he8 : e ≤ 1/8)
    (ht : 0 < t) (ht2 : t^2 ≤ e/32) :
    ‖multiplier e t‖ < 1 := by
  have ha : 0 ≤ alpha e := by unfold alpha; linarith
  have ha1 : alpha e ≤ 1 := by unfold alpha; linarith
  have ha2 : (alpha e)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha ha1 2
  have ht4 : t^4 ≤ e/32*t^2 := by
    calc
      t^4 = t^2*t^2 := by ring
      _ ≤ e/32*t^2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
  have hm : (alpha e)^2*t^4 ≤ t^4 := by
    simpa using mul_le_mul_of_nonneg_right ha2 (by positivity : 0 ≤ t^4)
  have hs : ‖multiplier e t‖^2 = 1-2*e*t^2+(alpha e)^2*t^4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (-1+alpha e*t^2)*(-1+alpha e*t^2)+t*t = _
    unfold alpha
    ring
  have hpos : 0 < e*t^2 := mul_pos he (by positivity)
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [hs]
  nlinarith

theorem bulb_inside (e t : ℝ) (he : 0 < e) (he8 : e ≤ 1/8)
    (ht : 0 < t) (ht2 : t^2 ≤ e/32) :
    ‖leftPoint e t+1‖ < 1/4 := by
  have ha : 0 ≤ alpha e := by unfold alpha; linarith
  have ha1 : alpha e ≤ 1 := by unfold alpha; linarith
  have ha2 : (alpha e)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha ha1 2
  have hb : 0 ≤ beta e := by unfold beta; linarith
  have hb3 : beta e ≤ 3 := by unfold beta; linarith
  have hb2 : (beta e)^2 ≤ 9 := by
    calc
      _ ≤ (3:ℝ)^2 := pow_le_pow_left₀ hb hb3 2
      _ = 9 := by norm_num
  have ht4 : t^4 ≤ e/32*t^2 := by
    calc
      t^4 = t^2*t^2 := by ring
      _ ≤ e/32*t^2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
  have ht21 : t^2 ≤ 1 := by linarith
  have ht6 : t^6 ≤ t^4 := by
    calc
      t^6 = t^2*t^4 := by ring
      _ ≤ 1*t^4 := mul_le_mul_of_nonneg_right ht21 (by positivity)
      _ = t^4 := one_mul _
  have hm1 : ((beta e)^2-alpha e)*t^4 ≤ 9*t^4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm2 : (alpha e)^2/4*t^6 ≤ t^6 := by
    simpa using mul_le_mul_of_nonneg_right (show (alpha e)^2/4 ≤ 1 by linarith)
      (by positivity : 0 ≤ t^6)
  have hs : ‖leftPoint e t+1‖^2 =
      1/16-e/2*t^2+((beta e)^2-alpha e)*t^4+(alpha e)^2/4*t^6 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,leftPoint]
    unfold alpha beta
    ring
  have hpos : 0 < e*t^2 := mul_pos he (by positivity)
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mp
  rw [hs]
  nlinarith

/-- The two points have the same height. The gap is second order with
limiting coefficient 11/4 as the interior margins tend to zero. -/
theorem horizontal_gap (e t : ℝ) (he : 0 < e) (he8 : e ≤ 1/8)
    (ht : 0 < t) (ht2 : t^2 ≤ e/32) :
    dist (rightPoint e t) (leftPoint e t) ≤ (11/4+2*e)*t^2 := by
  have ha : 0 ≤ alpha e := by unfold alpha; linarith
  have ha1 : alpha e ≤ 1 := by unfold alpha; linarith
  have ha2 : (alpha e)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha ha1 2
  have ht21 : t^2 ≤ 1 := by linarith
  have ht4 : t^4 ≤ t^2 := by
    calc
      t^4 = t^2*t^2 := by ring
      _ ≤ 1*t^2 := mul_le_mul_of_nonneg_right ht21 (sq_nonneg t)
      _ = t^2 := one_mul _
  have hm : (alpha e)^2/4*t^4 ≤ t^4 := by
    calc
      _ ≤ 1*t^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t^4 := one_mul _
  let d : ℝ := (11/4+2*e)*t^2-(alpha e)^2/4*t^4
  have hd : 0 ≤ d := by
    have hcoef : 1 ≤ 11/4+2*e := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
    dsimp [d]
    linarith
  have heq : rightPoint e t-leftPoint e t = (d:ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.ofReal_re]
      change (-3/4+(alpha e+1/4)*t^2-(alpha e)^2/4*t^4)-(-3/4-beta e*t^2) = d
      dsimp [d,alpha,beta]
      ring
    · rw [Complex.sub_im, Complex.ofReal_im]
      change (t-alpha e/2*t^3)-(t-alpha e/2*t^3) = 0
      ring
  rw [dist_eq_norm,heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
  dsimp [d]
  exact sub_le_self _ (by positivity)

theorem height_lower (e t : ℝ) (he : 0 < e) (he8 : e ≤ 1/8)
    (ht : 0 < t) (ht2 : t^2 ≤ e/32) :
    (1-e/64)*t ≤ dist root (rightPoint e t) := by
  have ha : 0 ≤ alpha e := by unfold alpha; linarith
  have ha1 : alpha e ≤ 1 := by unfold alpha; linarith
  have ht3 : t^3 ≤ e/32*t := by
    calc
      t^3 = t^2*t := by ring
      _ ≤ e/32*t := mul_le_mul_of_nonneg_right ht2 ht.le
  have hm : alpha e/2*t^3 ≤ (1/2)*t^3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [dist_comm,dist_eq_norm]
  have hi := Complex.im_le_norm (rightPoint e t-root)
  change t-alpha e/2*t^3-0 ≤ ‖rightPoint e t-root‖ at hi
  linarith

/-- The precise classical parameter-plane inputs. The two rays of angles
1/3 and 2/3, their common root, and the point at infinity give the
two open sides. No local-connectivity theorem is assumed. -/
structure RootCutData where
  U : Set ℂ
  V : Set ℂ
  openU : IsOpen U
  openV : IsOpen V
  disjoint : Disjoint U V
  cover : parameterSet \ {root} ⊆ U ∪ V
  cardioid : ∀ l : ℂ, ‖l‖ < 1 → multiplierImage l ∈ parameterSet ∩ U
  bulb : ∀ c : ℂ, ‖c+1‖ < 1/4 → c ∈ parameterSet ∩ V

/-- A separating root forces an actual local component obstruction. -/
theorem root_cut_failure (H : RootCutData) {a b : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (ha : a ∈ parameterSet ∩ H.U)
    (hb : b ∈ parameterSet ∩ H.V) (hd : r < dist root a) :
    ¬ JoinWithin parameterSet r a b := by
  intro h
  let C := connectedComponentIn (parameterSet ∩ closedBall a r) a
  have haC : a ∈ C := mem_connectedComponentIn ⟨ha.1,mem_closedBall_self hr⟩
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hcover : C ⊆ H.U ∪ H.V := by
    intro z hz
    have hs := connectedComponentIn_subset _ _ hz
    apply H.cover
    refine ⟨hs.1,?_⟩
    intro hzr
    have he : z = root := hzr
    subst z
    exact (not_le_of_gt hd) hs.2
  obtain ⟨z,_,hzU,hzV⟩ := hCp H.U H.V H.openU H.openV hcover
    ⟨a,haC,ha.2⟩ ⟨b,h,hb.2⟩
  exact (Set.disjoint_left.mp H.disjoint) hzU hzV

/-- Every C>11/4 eventually bounds the admissible endpoint tolerance by
C*r^2. This is an upper obstruction on the global MLC modulus, not a
positive lower modulus or a proof of MLC. -/
theorem asymptotic_quadratic_ceiling (H : RootCutData) (C : ℝ)
    (hC : 11/4 < C) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ¬ GoodAt parameterSet r (C*r^2) := by
  let e := min (1/8) ((C-11/4)/16)
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  have he8 : e ≤ 1/8 := min_le_left _ _
  have heC : e ≤ (C-11/4)/16 := min_le_right _ _
  refine ⟨e/16,by linarith,?_⟩
  intro r hr hr0
  let t := (1+e)*r
  have ht : 0 < t := mul_pos (by linarith) hr
  have htle : t ≤ e/8 := by
    have h1 : (1+e)*r ≤ 2*r := by
      exact mul_le_mul_of_nonneg_right (by linarith) hr.le
    dsimp [t]
    linarith
  have ht2 : t^2 ≤ e/32 := by
    have h1 := pow_le_pow_left₀ ht.le htle 2
    have h2 : e^2 ≤ e/8 := by
      calc
        e^2 = e*e := by ring
        _ ≤ (1/8)*e := mul_le_mul_of_nonneg_right he8 he.le
        _ = e/8 := by ring
    nlinarith
  have he2 : e^2 ≤ e/8 := by
    calc
      e^2 = e*e := by ring
      _ ≤ (1/8)*e := mul_le_mul_of_nonneg_right he8 he.le
      _ = e/8 := by ring
  have he3 : e^3 ≤ e/64 := by
    calc
      e^3 = e^2*e := by ring
      _ ≤ (e/8)*e := mul_le_mul_of_nonneg_right he2 he.le
      _ = e^2/8 := by ring
      _ ≤ e/64 := by linarith
  have hcoef : (11/4+2*e)*(1+e)^2 < C := by
    nlinarith
  have hcoef' : 1 < (1-e/64)*(1+e) := by nlinarith
  let a := rightPoint e t
  let b := leftPoint e t
  have ha : a ∈ parameterSet ∩ H.U := by
    dsimp [a]
    rw [cardioid_formula]
    exact H.cardioid _ (multiplier_inside e t he he8 ht ht2)
  have hb : b ∈ parameterSet ∩ H.V := H.bulb _ (bulb_inside e t he he8 ht ht2)
  have hd : dist a b < C*r^2 := by
    calc
      _ ≤ (11/4+2*e)*t^2 := horizontal_gap e t he he8 ht ht2
      _ = ((11/4+2*e)*(1+e)^2)*r^2 := by dsimp [t]; ring
      _ < _ := mul_lt_mul_of_pos_right hcoef (by positivity)
  have hroot : r < dist root a := by
    calc
      r < ((1-e/64)*(1+e))*r := by
        simpa using mul_lt_mul_of_pos_right hcoef' hr
      _ = (1-e/64)*t := by dsimp [t]; ring
      _ ≤ _ := height_lower e t he he8 ht ht2
  intro h
  exact root_cut_failure H hr.le ha hb hroot (h a ha.1 b hb.1 hd)

/-- The parabolic obstruction transfers to every sufficiently late
rational graph at any smaller window radius and larger tolerance. -/
theorem basilica_forces_graph_tail (H : RootCutData) (C : ℝ)
    (hC : 11/4 < C) :
    ∃ r₀ > 0, ∀ R, 0 < R → R ≤ r₀ →
      ∀ r δ : ℝ, r < R → C*R^2 < δ → TailFailure rationalGrid r δ := by
  obtain ⟨r₀,hr₀,h⟩ := asymptotic_quadratic_ceiling H C hC
  exact ⟨r₀,hr₀,fun R hR hR₀ r δ hr hd =>
    actual_tail_failure hR hr hd (h R hR hR₀)⟩


/-- Quantified normalized upper ceiling for the capped scalar profile. -/
theorem capped_tolerance_quadratic_ceiling (H : RootCutData) (C : ℝ)
    (hC : 11/4 < C) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      cappedTolerance parameterSet r / r^2 ≤ C := by
  obtain ⟨r₀,hr₀,h⟩ := asymptotic_quadratic_ceiling H C hC
  refine ⟨r₀,hr₀,fun r hr hle => ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < r^2)).mpr
  exact cappedTolerance_le_of_failure parameterSet r _ (h r hr hle)

end
end LoopsBasilicaDefect
