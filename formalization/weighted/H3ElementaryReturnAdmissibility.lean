import QuadraticUniformInverseDisks
import QuadraticCriticalWindow

/-!
# Actual regular elementary returns without a small orbit budget

The critical-value exclusion is deduced from injectivity on the
actual selected preimage component. All estimates are in the supplied
derivative-normalized affine coordinates, without changing either scale.
This is a local elementary-stage result, not the full marked H3 theorem.
-/

namespace H3ElementaryReturnAdmissibility

open Set Function Filter
open scoped Topology
open LoopsQuadraticCylinderCensus LoopsQuadraticInverseGraphMatching
open LoopsQuadraticUniformInverseDisks

noncomputable section

def elementaryTarget (c x a : ℂ) : Set ℂ :=
  Metric.ball (x^2+c) ‖2*x*a‖

def elementarySource (c x a : ℂ) : Set ℂ :=
  connectedComponentIn ((fun z : ℂ => z^2+c) ⁻¹' elementaryTarget c x a) x

/-- Injectivity on the actual component, not a quantitative orbit
separation premise, excludes the critical value from the target disk. -/
theorem elementary_critical_value_excluded (c x a : ℂ)
    (hx : x ≠ 0) (ha : a ≠ 0)
    (hi : InjOn (fun z : ℂ => z^2+c) (elementarySource c x a)) :
    c ∉ elementaryTarget c x a := by
  let F : ℂ → ℂ := fun z => z^2+c
  let V := elementaryTarget c x a
  let S := F ⁻¹' V
  let U := elementarySource c x a
  have hr : 0 < ‖(2:ℂ)*x*a‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha)
  have hS : IsOpen S :=
    Metric.isOpen_ball.preimage ((continuous_id.pow 2).add continuous_const)
  have hU : IsOpen U := hS.connectedComponentIn
  have hxS : x ∈ S := Metric.mem_ball_self hr
  have hV : IsPreconnected V := (convex_ball _ _).isPreconnected
  have honto : F '' U = V :=
    localized_component_image F S V (quadratic_open c)
      (quadratic_proper c).isClosedMap hS hV
      (fun _ hz => hz) (fun _ hz => hz.2) x hxS
  intro hc
  obtain ⟨z,hz,hzc⟩ : c ∈ F '' U := honto.symm ▸ hc
  have hsq : z^2 = 0 := by
    change z^2+c = c at hzc
    linear_combination hzc
  have hz0 : z = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hsq
  rw [hz0] at hz
  obtain ⟨t,ht,hnt,hne⟩ :=
    QuadraticCriticalWindow.open_contains_reflected_pair U hU hz
  apply hne
  exact hi ht hnt (by simp [neg_sq])

/-- The exact bound for the actual one-step normalized coefficient. -/
theorem elementary_coefficient_bound (c x a : ℂ)
    (hx : x ≠ 0) (ha : a ≠ 0)
    (hi : InjOn (fun z : ℂ => z^2+c) (elementarySource c x a)) :
    ‖a/(2*x)‖ ≤ 1/4 := by
  have hc := elementary_critical_value_excluded c x a hx ha hi
  have hd : ‖(2:ℂ)*x*a‖ ≤ ‖x‖^2 := by
    change c ∉ Metric.ball (x^2+c) ‖(2:ℂ)*x*a‖ at hc
    have he : c-(x^2+c) = -(x^2) := by ring
    simpa only [Metric.mem_ball,dist_eq_norm,he,norm_neg,norm_pow,not_lt] using hc
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hd
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by positivity : 0 < 2*‖x‖)).mpr
  by_contra! h
  have hprod := mul_lt_mul_of_pos_left h (by positivity : 0 < 2*‖x‖)
  nlinarith only [hprod,hd]

def rightRoot (w : ℂ) : ℂ := nearRoot 0 w 1

theorem rightRoot_square (w : ℂ) : (rightRoot w)^2 = w := by
  simpa only [rightRoot,add_zero] using nearRoot_spec 0 w 1

theorem rightRoot_close (w : ℂ) : ‖rightRoot w-1‖ ≤ ‖w-1‖ := by
  have h := nearRoot_linear_bound 0 0 1 w 1 (by norm_num)
  change ‖nearRoot 0 w 1-1‖ ≤ ‖w-1‖
  rw [norm_sub_rev (nearRoot 0 w 1) 1,norm_sub_rev w 1]
  simpa only [norm_one,mul_one,sub_self,norm_zero,add_zero] using h

/-- Sector control includes the boundary point zero, where the two
quadratic roots meet. -/
theorem rightRoot_sector (w : ℂ) (hw : ‖w-1‖ ≤ 1) :
    0 ≤ (rightRoot w).re ∧ |(rightRoot w).im| ≤ (rightRoot w).re := by
  let s := rightRoot w
  have hs := (rightRoot_close w).trans hw
  have hr := Complex.re_le_norm (1-s)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hr
  have hsr : 0 ≤ s.re := by linarith
  have hwr := Complex.re_le_norm (1-w)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hwr
  have hwre : 0 ≤ w.re := by linarith
  have hsq : s.re*s.re-s.im*s.im = w.re := by
    have h := congrArg Complex.re (rightRoot_square w)
    change (s^2).re = w.re at h
    rwa [pow_two,Complex.mul_re] at h
  refine ⟨hsr,?_⟩
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt)
    (show 0 < |s.im|+s.re by linarith)
  nlinarith only [hp,hsq,hwre,sq_abs s.im]

/-- Uniform square-root modulus of continuity on the entire closed
discriminant disk, including a critical value on its boundary. -/
theorem rightRoot_pair (u v : ℂ) (hu : ‖u-1‖ ≤ 1) (hv : ‖v-1‖ ≤ 1) :
    ‖rightRoot u-rightRoot v‖^2 ≤ ‖u-v‖ := by
  let s := rightRoot u
  let t := rightRoot v
  obtain ⟨hsr,hsi⟩ := rightRoot_sector u hu
  obtain ⟨htr,hti⟩ := rightRoot_sector v hv
  have hmul : |s.im*t.im| ≤ s.re*t.re := by
    rw [abs_mul]
    exact mul_le_mul hsi hti (abs_nonneg _) hsr
  have hdot : 0 ≤ s.re*t.re+s.im*t.im := by
    linarith [neg_abs_le (s.im*t.im)]
  have hsquares : ‖s-t‖^2 ≤ ‖s+t‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
    nlinarith only [hdot]
  have hsign : ‖s-t‖ ≤ ‖s+t‖ := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < ‖s-t‖+‖s+t‖ by linarith [norm_nonneg (s+t)])
    nlinarith only [hp,hsquares]
  have he : (s-t)*(s+t) = u-v := by
    have hsu : s^2=u := rightRoot_square u
    have hsv : t^2=v := rightRoot_square v
    linear_combination hsu-hsv
  change ‖s-t‖^2 ≤ ‖u-v‖
  calc
    ‖s-t‖^2 ≤ ‖s-t‖*‖s+t‖ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hsign (norm_nonneg _)
    _ = ‖u-v‖ := by rw [← norm_mul,he]

def discriminant (b w : ℂ) : ℂ := 1+4*b*w

theorem discriminant_distance (b w : ℂ) :
    ‖discriminant b w-1‖ = 4*‖b‖*‖w‖ := by
  rw [show discriminant b w-1 = 4*b*w by unfold discriminant; ring,
    norm_mul,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]

def elementaryInverse (b w : ℂ) : ℂ :=
  2*w/(1+rightRoot (discriminant b w))

theorem elementaryInverse_zero (b : ℂ) : elementaryInverse b 0 = 0 := by
  simp [elementaryInverse]

theorem elementary_denominator (b w : ℂ) (hb : ‖b‖ ≤ 1/4) (hw : ‖w‖ ≤ 1) :
    1 ≤ ‖1+rightRoot (discriminant b w)‖ := by
  have hdist : ‖discriminant b w-1‖ ≤ 1 := by
    rw [discriminant_distance]
    nlinarith only [mul_le_mul_of_nonneg_right (show 4*‖b‖ ≤ 1 by linarith)
      (norm_nonneg w),hw]
  have hc := (rightRoot_close (discriminant b w)).trans hdist
  have h := norm_add_le (1+rightRoot (discriminant b w))
    (1-rightRoot (discriminant b w))
  rw [show (1+rightRoot (discriminant b w))+
      (1-rightRoot (discriminant b w)) = (2:ℂ) by ring,
    show ‖(2:ℂ)‖ = 2 by norm_num,norm_sub_rev 1] at h
  linarith

theorem elementary_inverse_bound (b w : ℂ) (hb : ‖b‖ ≤ 1/4) (hw : ‖w‖ ≤ 1) :
    ‖elementaryInverse b w‖ ≤ 2*‖w‖ := by
  have hd := elementary_denominator b w hb hw
  rw [elementaryInverse,norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by linarith : 0 < ‖1+rightRoot (discriminant b w)‖)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*‖w‖ by positivity)]

/-- The exact physical normalized return equation. -/
theorem elementary_inverse_equation (b w : ℂ) (hb : ‖b‖ ≤ 1/4) (hw : ‖w‖ ≤ 1) :
    elementaryInverse b w + b*(elementaryInverse b w)^2 = w := by
  let s := rightRoot (discriminant b w)
  have hs : s^2 = 1+4*b*w := rightRoot_square (discriminant b w)
  have hd : 1+s ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le zero_lt_one (elementary_denominator b w hb hw))
  change 2*w/(1+s)+b*(2*w/(1+s))^2 = w
  field_simp [hd]
  linear_combination -w*hs

theorem elementary_inverse_analytic (b : ℂ) (hb : ‖b‖ ≤ 1/4) :
    AnalyticOnNhd ℂ (elementaryInverse b) (Metric.ball (0:ℂ) 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using hw
  have hdisc : discriminant b w ∈ Metric.ball (1:ℂ) 1 := by
    rw [Metric.mem_ball,dist_eq_norm,discriminant_distance]
    exact (show 4*‖b‖*‖w‖ ≤ ‖w‖ by
      nlinarith only [mul_le_mul_of_nonneg_right (show 4*‖b‖ ≤ 1 by linarith)
        (norm_nonneg w)]).trans_lt hw'
  have ha : AnalyticAt ℂ (discriminant b) w :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hroot : AnalyticAt ℂ rightRoot (discriminant b w) := by
    apply (nearRoot_analyticOn 0 1 1 (by simp) (by simp))
    simpa using hdisc
  have hc : AnalyticAt ℂ (fun z => rightRoot (discriminant b z)) w :=
    AnalyticAt.comp (g := rightRoot) (f := discriminant b) hroot ha
  have hden : (1:ℂ)+rightRoot (discriminant b w) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      (elementary_denominator b w hb hw'.le))
  exact (analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.add hc) hden

/-- In the original normalized coordinates, lower and upper distortion
on every fixed interior subdisk. No change of physical scale. -/
theorem elementary_inverse_two_sided (b : ℂ) (hb : ‖b‖ ≤ 1/4)
    (r : ℝ) (hr : r < 1) (u v : ℂ) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    (1/2)*‖u-v‖ ≤ ‖elementaryInverse b u-elementaryInverse b v‖ ∧
      ‖elementaryInverse b u-elementaryInverse b v‖ ≤ ‖u-v‖/(1-r) := by
  let s := elementaryInverse b u
  let t := elementaryInverse b v
  have hsu : s+b*s^2=u := elementary_inverse_equation b u hb (hu.trans hr.le)
  have hsv : t+b*t^2=v := elementary_inverse_equation b v hb (hv.trans hr.le)
  have hsn : ‖s‖ ≤ 2*‖u‖ := elementary_inverse_bound b u hb (hu.trans hr.le)
  have htn : ‖t‖ ≤ 2*‖v‖ := elementary_inverse_bound b v hb (hv.trans hr.le)
  have he : (s-t)*(1+b*(s+t)) = u-v := by linear_combination hsu-hsv
  have hn : ‖b*(s+t)‖ ≤ r := by
    rw [norm_mul]
    calc
      ‖b‖*‖s+t‖ ≤ ‖b‖*(‖s‖+‖t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (1/4)*(2*r+2*r) :=
        mul_le_mul hb (add_le_add (hsn.trans (by linarith)) (htn.trans (by linarith)))
          (by positivity) (by norm_num)
      _ = r := by ring
  have hup : ‖1+b*(s+t)‖ ≤ 2 := by
    have h := norm_add_le (1:ℂ) (b*(s+t))
    rw [norm_one] at h
    linarith
  have hlo : 1-r ≤ ‖1+b*(s+t)‖ := by
    have h := norm_sub_le (1+b*(s+t)) (b*(s+t))
    rw [add_sub_cancel_right,norm_one] at h
    linarith
  have hf : ‖s-t‖*‖1+b*(s+t)‖=‖u-v‖ := by rw [← norm_mul,he]
  have h1 := mul_le_mul_of_nonneg_left hup (norm_nonneg (s-t))
  have h2 := mul_le_mul_of_nonneg_left hlo (norm_nonneg (s-t))
  change (1/2)*‖u-v‖ ≤ ‖s-t‖ ∧ ‖s-t‖ ≤ ‖u-v‖/(1-r)
  exact ⟨by linarith, (le_div_iff₀ (sub_pos.mpr hr)).mpr (h2.trans_eq hf)⟩

/-- Uniform convergence control when the actual normalized coefficient
varies. The bound holds on the closed target disk, even at a boundary
critical value. -/
theorem elementary_inverse_parameter_bound (b d w : ℂ)
    (hb : ‖b‖ ≤ 1/4) (hd : ‖d‖ ≤ 1/4) (hw : ‖w‖ ≤ 1) :
    ‖elementaryInverse b w-elementaryInverse d w‖ ≤ 4*Real.sqrt ‖b-d‖ := by
  let s := rightRoot (discriminant b w)
  let t := rightRoot (discriminant d w)
  have hdisc (q : ℂ) (hq : ‖q‖ ≤ 1/4) : ‖discriminant q w-1‖ ≤ 1 := by
    rw [discriminant_distance]
    nlinarith only [mul_le_mul_of_nonneg_right (show 4*‖q‖ ≤ 1 by linarith)
      (norm_nonneg w),hw]
  have hr := rightRoot_pair (discriminant b w) (discriminant d w)
    (hdisc b hb) (hdisc d hd)
  change ‖s-t‖^2 ≤ ‖discriminant b w-discriminant d w‖ at hr
  have he : discriminant b w-discriminant d w = 4*(b-d)*w := by
    unfold discriminant
    ring
  rw [he,norm_mul,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at hr
  have hsq : ‖s-t‖^2 ≤ (2*Real.sqrt ‖b-d‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    nlinarith only [hr,mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*‖b-d‖ by positivity)]
  have hst : ‖s-t‖ ≤ 2*Real.sqrt ‖b-d‖ := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < ‖s-t‖+2*Real.sqrt ‖b-d‖ by
      linarith [Real.sqrt_nonneg ‖b-d‖])
    nlinarith only [hsq,hp]
  have hs : 1 ≤ ‖1+s‖ := elementary_denominator b w hb hw
  have ht : 1 ≤ ‖1+t‖ := elementary_denominator d w hd hw
  have hsn : 1+s ≠ 0 := norm_pos_iff.mp (by linarith)
  have htn : 1+t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hform : elementaryInverse b w-elementaryInverse d w =
      2*w*(t-s)/((1+s)*(1+t)) := by
    change 2*w/(1+s)-2*w/(1+t) = _
    field_simp [hsn,htn]
    <;> ring
  rw [hform,norm_div,norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,
    norm_sub_rev t s]
  have hden : 1 ≤ ‖1+s‖*‖1+t‖ := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg (1+t)),ht]
  apply (div_le_iff₀ (by linarith : 0 < ‖1+s‖*‖1+t‖)).mpr
  have hnum : 2*‖w‖*‖s-t‖ ≤ 4*Real.sqrt ‖b-d‖ := by
    calc
      2*‖w‖*‖s-t‖ ≤ 2*1*(2*Real.sqrt ‖b-d‖) :=
        mul_le_mul (by linarith) hst (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  exact hnum.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hden
      (show 0 ≤ 4*Real.sqrt ‖b-d‖ by positivity)])

/-- No replacement source component is selected. The explicit inverse
lands in the actual physical component through the supplied anchor. -/
theorem elementary_actual_return_chart (c x a : ℂ)
    (hx : x ≠ 0) (ha : a ≠ 0)
    (hi : InjOn (fun z : ℂ => z^2+c) (elementarySource c x a)) :
    let b := a/(2*x)
    ‖b‖ ≤ 1/4 ∧
    AnalyticOnNhd ℂ (elementaryInverse b) (Metric.ball (0:ℂ) 1) ∧
    (∀ w ∈ Metric.ball (0:ℂ) 1, ∀ z : ℂ,
      (x+a*z ∈ elementarySource c x a ∧
        (x+a*z)^2+c = x^2+c+(2*x*a)*w) ↔ z = elementaryInverse b w) ∧
    ∀ (r : ℝ), r < 1 → ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r →
      (1/2)*‖u-v‖ ≤ ‖elementaryInverse b u-elementaryInverse b v‖ ∧
      ‖elementaryInverse b u-elementaryInverse b v‖ ≤ ‖u-v‖/(1-r) := by
  let b := a/(2*x)
  let D := Metric.ball (0:ℂ) 1
  let S := (fun z : ℂ => z^2+c) ⁻¹' elementaryTarget c x a
  let U := elementarySource c x a
  let G : ℂ → ℂ := fun w => x+a*elementaryInverse b w
  have hb : ‖b‖ ≤ 1/4 := elementary_coefficient_bound c x a hx ha hi
  have hg := elementary_inverse_analytic b hb
  have hphysical (z : ℂ) : (x+a*z)^2+c = x^2+c+(2*x*a)*(z+b*z^2) := by
    dsimp [b]
    field_simp [hx] <;> ring
  have hret (w : ℂ) (hw : w ∈ D) : (G w)^2+c = x^2+c+(2*x*a)*w := by
    have hw' : ‖w‖ ≤ 1 := (show ‖w‖ < 1 by
      simpa [D,Metric.mem_ball,dist_zero_right] using hw).le
    change (x+a*elementaryInverse b w)^2+c = _
    rw [hphysical,elementary_inverse_equation b w hb hw']
  have hGS : G '' D ⊆ S := by
    rintro _ ⟨w,hw,rfl⟩
    have hw' : ‖w‖ < 1 := by simpa [D,Metric.mem_ball,dist_zero_right] using hw
    have hB : 0 < ‖(2:ℂ)*x*a‖ :=
      norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hx) ha)
    change (G w)^2+c ∈ elementaryTarget c x a
    rw [elementaryTarget,Metric.mem_ball,dist_eq_norm,hret w hw,
      add_sub_cancel_left,norm_mul]
    simpa using mul_lt_mul_of_pos_left hw' hB
  have hGc : IsPreconnected (G '' D) := by
    apply (convex_ball (0:ℂ) 1).isPreconnected.image
    intro w hw
    exact (continuousAt_const.add (continuousAt_const.mul (hg w hw).continuousAt)).continuousWithinAt
  have hxG : x ∈ G '' D := ⟨0,by simp [D],by simp [G,elementaryInverse_zero]⟩
  have hGU : G '' D ⊆ U := hGc.subset_connectedComponentIn hxG hGS
  have hGw (w : ℂ) (hw : w ∈ D) : G w ∈ U := hGU ⟨w,hw,rfl⟩
  refine ⟨hb,hg,?_,?_⟩
  · intro w hw z
    constructor
    · rintro ⟨hz,he⟩
      have he' : x+a*z = G w := hi hz (hGw w hw) (he.trans (hret w hw).symm)
      change x+a*z = x+a*elementaryInverse b w at he'
      have hh : a*(z-elementaryInverse b w)=0 := by linear_combination he'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)
    · intro he
      subst z
      exact ⟨hGw w hw,hret w hw⟩
  · exact fun r hr u v hu hv => elementary_inverse_two_sided b hb r hr u v hu hv

/-- The actual normalized coefficient space is compact. Every
sequence of elementary inverse graphs has a common subsequence with
uniform convergence on the full closed target disk; the limit retains
a noncollapsed analytic inverse on the open disk. -/
theorem elementary_graph_sequence_limit (c x a : ℕ → ℂ)
    (hx : ∀ j, x j ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hi : ∀ j, InjOn (fun z : ℂ => z^2+c j) (elementarySource (c j) (x j) (a j))) :
    ∃ (b : ℂ) (φ : ℕ → ℕ), ‖b‖ ≤ 1/4 ∧ StrictMono φ ∧
      TendstoUniformlyOn
        (fun j => elementaryInverse (a (φ j)/(2*x (φ j)))) (elementaryInverse b)
        atTop (Metric.closedBall (0:ℂ) 1) ∧
      AnalyticOnNhd ℂ (elementaryInverse b) (Metric.ball (0:ℂ) 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 →
        elementaryInverse b w+b*(elementaryInverse b w)^2=w) ∧
      ∀ r : ℝ, r < 1 → ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r →
        (1/2)*‖u-v‖ ≤ ‖elementaryInverse b u-elementaryInverse b v‖ ∧
        ‖elementaryInverse b u-elementaryInverse b v‖ ≤ ‖u-v‖/(1-r) := by
  let B : ℕ → ℂ := fun j => a j/(2*x j)
  have hB (j : ℕ) : ‖B j‖ ≤ 1/4 :=
    elementary_coefficient_bound (c j) (x j) (a j) (hx j) (ha j) (hi j)
  have hm (j : ℕ) : B j ∈ Metric.closedBall (0:ℂ) (1/4) := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hB j
  obtain ⟨b,hb,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) (1/4)).tendsto_subseq hm
  have hb' : ‖b‖ ≤ 1/4 := by simpa [Metric.mem_closedBall,dist_zero_right] using hb
  refine ⟨b,φ,hb',hφ,?_,elementary_inverse_analytic b hb',
    fun w hw => elementary_inverse_equation b w hb' hw,
    fun r hr u v hu hv => elementary_inverse_two_sided b hb' r hr u v hu hv⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : Continuous (fun z : ℂ => 4*Real.sqrt ‖z-b‖) := by fun_prop
  have hlim' : Tendsto (fun j => 4*Real.sqrt ‖B (φ j)-b‖) atTop (𝓝 (0:ℝ)) := by
    have h := hc.continuousAt.tendsto.comp hlim
    simpa [Function.comp_def] using h
  have hsmall : ∀ᶠ j in atTop, 4*Real.sqrt ‖B (φ j)-b‖ < ε :=
    (tendsto_order.1 hlim').2 ε hε
  filter_upwards [hsmall] with j hj w hw
  have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hw
  rw [dist_eq_norm,norm_sub_rev]
  exact (elementary_inverse_parameter_bound (B (φ j)) b w (hB (φ j)) hb' hw').trans_lt hj

end
end H3ElementaryReturnAdmissibility
