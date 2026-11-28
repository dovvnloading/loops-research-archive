import ActualCrestEndpointDrift
import ActualCrestAngularDrift

/-!
# The actual selected transport approaches its limit from above

Both new geometric signs enter the existing all-density modulus formula:
the actual crossing angle is smaller on the common collar, and its actual
maximal radius is larger.  The integral comparison is transferred back to
the literal polynomial-image path families and their physical parent.
-/

namespace ActualCrestWidthDrift

open Set Function MeasureTheory
open NearTwoTip NearTwoShooting LimitingCrestQuadraticReturn LimitingCrest
open LoopsLimitingCrestParameter GlobalCrestCrossing GlobalCrestOrder
open ActualCrestWidth ActualCrestParentPaths CrestConformalModulus
open CrestIntegralLimit ActualCrestEndpointDrift ActualCrestAngularDrift

noncomputable section

private theorem actual_integrand_ge_one {p : ℕ} {c s : ℝ}
    (F : Family p c) (hs : s ∈ radiusInterval) :
    (1 : ℝ) ≤ radialIntegrand (realAngle F) s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hang := angle_bounds F s
  change 0 < Real.arccos (realAngle F s) ∧
    Real.arccos (realAngle F s) ≤ Real.pi at hang
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
  have hprod := mul_le_mul_of_nonneg_left hang.2 hs0.le
  have hcap := mul_le_mul hs.2 hpi Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 133/2000)
  have hden : s*Real.arccos (realAngle F s) ≤ 1 := by
    linarith only [hprod,hcap]
  have hpos := mul_pos hs0 hang.1
  have h := one_div_le_one_div_of_le hpos hden
  simpa only [one_div_one,radialIntegrand] using h

/-- The complete actual radial integral exceeds its limiting integral
by a positive multiple of the first dynamical scale.  The sign uses
both the actual angular displacement and the actual maximal endpoint. -/
theorem actual_integral_signed_gap {p : ℕ} (hp : 100 ≤ p) {c k₀ r r₀ : ℝ}
    (hc : ActualTip p c) (hk₀ : k₀ ∈ parameterInterval)
    (hroot : relation k₀ = 0) (F : Family p c)
    (hr : r ∈ Icc (1/16 : ℝ) (133/2000)) (he : terminal F r = -1)
    (hr₀ : r₀ ∈ Icc (1/16 : ℝ) (133/2000)) (he₀ : crestTerminal k₀ r₀ = -1) :
    (3/50 : ℝ)*scale p <
      (∫ s in (1/16 : ℝ)..r, radialIntegrand (realAngle F) s)-
      (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s) := by
  have hb := actual_endpoint_signed_bounds hp hc hk₀ hroot F hr he hr₀ he₀
  have horder : r₀ < r := by linarith only [hb.1,scale_pos p]
  have hcont := GlobalCrestCoefficient.actual_integrand_continuousOn (by omega) hc F
  have hact0 : IntervalIntegrable (radialIntegrand (realAngle F)) volume (1/16) r₀ :=
    (hcont.mono (fun s hs => ⟨hs.1,hs.2.trans hr₀.2⟩)).intervalIntegrable_of_Icc hr₀.1
  have htail : IntervalIntegrable (radialIntegrand (realAngle F)) volume r₀ r :=
    (hcont.mono (fun s hs => ⟨hr₀.1.trans hs.1,hs.2.trans hr.2⟩)).intervalIntegrable_of_Icc horder.le
  have hmodel : IntervalIntegrable (radialIntegrand (crossingCos k₀)) volume (1/16) r₀ :=
    ((full_integrand_continuousOn hk₀).mono
      (fun s hs => ⟨hs.1,by linarith [hs.2,hr₀.2]⟩)).intervalIntegrable_of_Icc hr₀.1
  have hcommon := intervalIntegral.integral_mono_on hr₀.1 hmodel hact0
    (fun s hs => (actual_radialIntegrand_gt hp hc hk₀ hroot F
      (show s ∈ Icc (1/16 : ℝ) (1/8) from
        ⟨hs.1,by linarith [hs.2,hr₀.2]⟩)).le)
  have htailbound : r-r₀ ≤ ∫ s in r₀..r, radialIntegrand (realAngle F) s := by
    have h := intervalIntegral.integral_mono_on horder.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume r₀ r)
      htail (fun s hs => actual_integrand_ge_one F
        (show s ∈ radiusInterval from ⟨hr₀.1.trans hs.1,hs.2.trans hr.2⟩))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using h
  have hsum := intervalIntegral.integral_add_adjacent_intervals hact0 htail
  linarith only [hcommon,htailbound,hsum,hb.1]

/-- The new signed gap holds for the independently defined all-density
modulus of the actual polynomial-image descendant family. -/
theorem actual_descendant_modulus_signed_gap {p : ℕ} (hp : 100 ≤ p)
    {c k₀ r r₀ : ℝ} (hc : ActualTip p c) (hk₀ : k₀ ∈ parameterInterval)
    (hroot : relation k₀ = 0) (F : Family p c)
    (hr : r ∈ Icc (1/16 : ℝ) (133/2000)) (he : terminal F r = -1)
    (hr₀ : r₀ ∈ Icc (1/16 : ℝ) (133/2000)) (he₀ : crestTerminal k₀ r₀ = -1) :
    (3/50 : ℝ)*scale p <
      (modulus (descendants (by omega) hc F r)).toReal-
      (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s) := by
  rw [descendants_width_eq_integral (by omega) hc
    (UniformCrestSupport.actual_strict_support (by omega) hc) F hr]
  exact actual_integral_signed_gap hp hc hk₀ hroot F hr he hr₀ he₀

/-- The literal selected transport ratio lies strictly above its existing
limiting coefficient.  Both numerator and denominator are the archive's
all-density physical path-family moduli. -/
theorem actual_physical_ratio_gt_limit {p : ℕ} (hp : 100 ≤ p)
    {c k₀ r r₀ : ℝ} (hc : ActualTip p c) (hk₀ : k₀ ∈ parameterInterval)
    (hroot : relation k₀ = 0) (F : Family p c)
    (hr : r ∈ Icc (1/16 : ℝ) (133/2000)) (he : terminal F r = -1)
    (hr₀ : r₀ ∈ Icc (1/16 : ℝ) (133/2000)) (he₀ : crestTerminal k₀ r₀ = -1) :
    fullModelCoefficient k₀ r₀ <
      (modulus (descendants (by omega) hc F r)).toReal /
        (modulus (parentFamily c p)).toReal := by
  have hp17 : 17 ≤ p := by omega
  have hS := UniformCrestSupport.actual_strict_support hp17 hc
  have hratio : (modulus (descendants (by omega) hc F r)).toReal /
      (modulus (parentFamily c p)).toReal = radialCoefficient p (realAngle F) r := by
    calc
      _ = widthRatio hp17 hc F r := by
        unfold widthRatio
        rw [parentWidth_eq_modulus hp17 hc]
      _ = _ := widthRatio_eq_radialCoefficient hp17 hc hS F hr
  rw [hratio]
  let I₀ : ℝ := ∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s
  let I : ℝ := ∫ s in (1/16 : ℝ)..r, radialIntegrand (realAngle F) s
  have hgap := actual_integral_signed_gap hp hc hk₀ hroot F hr he hr₀ he₀
  have hstrict : I₀ < I := by
    change (3/50 : ℝ)*scale p < I-I₀ at hgap
    linarith only [hgap,scale_pos p]
  have hmodel : IntervalIntegrable (radialIntegrand (crossingCos k₀)) volume (1/16) r₀ :=
    ((full_integrand_continuousOn hk₀).mono
      (fun s hs => ⟨hs.1,by linarith [hs.2,hr₀.2]⟩)).intervalIntegrable_of_Icc hr₀.1
  have hI₀ : 0 ≤ I₀ := by
    have h := intervalIntegral.integral_mono_on hr₀.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (1/16) r₀)
      hmodel (fun s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        have hsfull : s ∈ Icc (1/16 : ℝ) (1/8) :=
          ⟨hs.1,by linarith [hs.2,hr₀.2]⟩
        have ha : 0 < Real.arccos (crossingCos k₀ s) :=
          Real.arccos_pos.mpr (full_crossingCos_bounds hk₀ hsfull).2
        dsimp [radialIntegrand]
        positivity)
    simpa only [intervalIntegral.integral_zero] using h
  have hpR : (100 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith only [hpR]
  have hdiv : 2/(p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith only [hpR])
  have hbase : 0 < 2-2/(p : ℝ) := by linarith only [hdiv]
  have hbase2 : 2-2/(p : ℝ) < 2 := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hp0]
  have hlog := (GlobalCrestCoefficient.parent_log_bounds hp17).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs := Real.log_lt_log hbase hbase2
  have hfactor : 2*Real.pi/Real.log 2 ≤ 2*Real.pi/Real.log (2-2/(p : ℝ)) := by
    apply (div_le_div_iff₀ hlog2 hlog).mpr
    exact mul_le_mul_of_nonneg_left hlogs.le (by positivity)
  have hfactorPos : 0 < 2*Real.pi/Real.log (2-2/(p : ℝ)) := by positivity
  change (2*Real.pi/Real.log 2)*I₀ < (2*Real.pi/Real.log (2-2/(p : ℝ)))*I
  exact (mul_le_mul_of_nonneg_right hfactor hI₀).trans_lt
    (mul_lt_mul_of_pos_left hstrict hfactorPos)


/-! ## Quantitative first-order bridge

The following estimates use literal selected crossings and an existing
full model root on the same physical circles. They are not a replacement
for the original dynamical path families.
-/

/-- Uniform inverse-angle regularity on the complete angular corridor. -/
private theorem arccos_lipschitz_small {u v : ℝ}
    (hu : u ∈ Icc (-1/10 : ℝ) (1/10))
    (hv : v ∈ Icc (-1/10 : ℝ) (1/10)) :
    |Real.arccos u - Real.arccos v| ≤ 2*|u-v| := by
  have hdiff (x : ℝ) (hx : x ∈ Icc (-1/10 : ℝ) (1/10)) :
      DifferentiableAt ℝ Real.arccos x := by
    exact (Real.hasDerivAt_arccos (by linarith [hx.1])
      (by linarith [hx.2])).differentiableAt
  have hderiv (x : ℝ) (hx : x ∈ Icc (-1/10 : ℝ) (1/10)) :
      ‖deriv Real.arccos x‖ ≤ (2 : ℝ) := by
    have hsq : x^2 ≤ (1/10 : ℝ)^2 :=
      sq_le_sq' (by linarith [hx.1] : -(1/10 : ℝ) ≤ x) hx.2
    have hrad : 0 ≤ 1-x^2 := by nlinarith only [hsq]
    have hsquare := Real.sq_sqrt hrad
    have hn := Real.sqrt_nonneg (1-x^2)
    have hlo : (1/2 : ℝ) ≤ Real.sqrt (1-x^2) := by
      nlinarith only [hsq,hsquare,hn]
    have hpos : 0 < Real.sqrt (1-x^2) := by linarith only [hlo]
    have hd : deriv Real.arccos x = -(1 / Real.sqrt (1-x^2)) :=
      (Real.hasDerivAt_arccos (x := x) (by linarith [hx.1])
        (by linarith [hx.2])).deriv
    rw [hd]
    change |-(1 / Real.sqrt (1-x^2))| ≤ (2 : ℝ)
    rw [abs_neg, abs_div, abs_one, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (by linarith only [hlo])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.arccos) (s := Icc (-1/10 : ℝ) (1/10)) (C := 2)
    hdiff hderiv (convex_Icc _ _) hv hu
  simpa only [Real.norm_eq_abs] using h

/-- Even at the ends of the entire certified angular corridor, the
inverse-angle denominator has a period-independent lower bound. -/
private theorem arccos_one_le {u : ℝ}
    (hu : u ∈ Icc (-1/10 : ℝ) (1/10)) : (1 : ℝ) ≤ Real.arccos u := by
  have hzero : (0 : ℝ) ∈ Icc (-1/10 : ℝ) (1/10) := by constructor <;> norm_num
  have h := arccos_lipschitz_small hu hzero
  rw [Real.arccos_zero, sub_zero] at h
  have hsmall : |u| ≤ (1/10 : ℝ) :=
    abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
  have hlow := (abs_le.mp h).1
  linarith only [hlow,hsmall,Real.pi_gt_three]

/-- The reciprocal-angle modulus density is uniformly Lipschitz with
respect to the literal crossing angle on the whole physical collar. -/
private theorem radialIntegrand_angle_lipschitz {s u v : ℝ}
    (hs : s ∈ radiusInterval)
    (hu : u ∈ Icc (-1/10 : ℝ) (1/10))
    (hv : v ∈ Icc (-1/10 : ℝ) (1/10)) :
    |radialIntegrand (fun _ => u) s -
      radialIntegrand (fun _ => v) s| ≤ 32*|u-v| := by
  have ha : (1 : ℝ) ≤ Real.arccos u := arccos_one_le hu
  have hb : (1 : ℝ) ≤ Real.arccos v := arccos_one_le hv
  have hab : |Real.arccos v - Real.arccos u| ≤ 2*|u-v| := by
    simpa only [abs_sub_comm] using arccos_lipschitz_small hu hv
  have hspos : 0 < s := by linarith [hs.1]
  have hap : 0 < Real.arccos u := by linarith only [ha]
  have hbp : 0 < Real.arccos v := by linarith only [hb]
  have hden : (1/16 : ℝ) ≤ s*Real.arccos u*Real.arccos v := by
    have h1 := mul_le_mul hs.1 ha (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith only [hs.1] : (0 : ℝ) ≤ s)
    have h2 := mul_le_mul h1 hb (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg hspos.le hap.le)
    nlinarith only [h2]
  have hdenpos : 0 < s*Real.arccos u*Real.arccos v := by
    linarith only [hden]
  have hid : radialIntegrand (fun _ => u) s -
      radialIntegrand (fun _ => v) s =
        (Real.arccos v-Real.arccos u) /
          (s*Real.arccos u*Real.arccos v) := by
    unfold radialIntegrand
    field_simp [hspos.ne', hap.ne', hbp.ne'] <;> ring
  rw [hid, abs_div, abs_of_pos hdenpos]
  apply (div_le_iff₀ hdenpos).mpr
  calc
    |Real.arccos v-Real.arccos u| ≤ 2*|u-v| := hab
    _ = (32*|u-v|)*(1/16 : ℝ) := by ring
    _ ≤ (32*|u-v|)*(s*Real.arccos u*Real.arccos v) :=
      mul_le_mul_of_nonneg_left hden (by positivity)

/-- A new uniform *upper* exponential error for the complete moving
actual integral. The previously archived signed lower estimate is kept
separate: this is the missing half required to pin down the true rate. -/
private theorem actual_integral_gap_upper {p : ℕ} (hp : 100 ≤ p)
    {c k₀ r r₀ : ℝ}
    (hc : ActualTip p c) (hk₀ : k₀ ∈ parameterInterval)
    (hroot : relation k₀ = 0) (F : Family p c)
    (hr : r ∈ Icc (1/16 : ℝ) (133/2000)) (he : terminal F r = -1)
    (hr₀ : r₀ ∈ Icc (1/16 : ℝ) (133/2000))
    (he₀ : crestTerminal k₀ r₀ = -1) :
    (∫ s in (1/16 : ℝ)..r, radialIntegrand (realAngle F) s) -
      (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s) <
        (40000 : ℝ)*scale p := by
  have hp17 : 17 ≤ p := by omega
  have hs := scale_pos p
  have hb := actual_endpoint_signed_bounds hp hc hk₀ hroot F hr he hr₀ he₀
  have horder : r₀ ≤ r := by linarith only [hb.1,hs]
  have hcont := GlobalCrestCoefficient.actual_integrand_continuousOn hp17 hc F
  have hactual : IntervalIntegrable (radialIntegrand (realAngle F))
      volume (1/16) r₀ :=
    (hcont.mono (fun s hs => ⟨hs.1,hs.2.trans hr₀.2⟩)).intervalIntegrable_of_Icc hr₀.1
  have htail : IntervalIntegrable (radialIntegrand (realAngle F)) volume r₀ r :=
    (hcont.mono (fun s hs => ⟨hr₀.1.trans hs.1,hs.2.trans hr.2⟩)).intervalIntegrable_of_Icc horder
  have hmodel : IntervalIntegrable (radialIntegrand (crossingCos k₀))
      volume (1/16) r₀ :=
    ((full_integrand_continuousOn hk₀).mono
      (fun s hs => ⟨hs.1,by linarith [hs.2,hr₀.2]⟩)).intervalIntegrable_of_Icc hr₀.1
  have hpoint (s : ℝ) (hst : s ∈ Icc (1/16 : ℝ) r₀) :
      |radialIntegrand (realAngle F) s -
        radialIntegrand (crossingCos k₀) s| ≤ 7566720*scale p := by
    have hsFull : s ∈ GlobalCrestCrossing.Radius :=
      ⟨hst.1,by linarith [hst.2,hr₀.2]⟩
    have hsWindow : s ∈ radiusInterval :=
      ⟨hst.1,by linarith [hst.2,hr₀.2]⟩
    have hu0 := GlobalCrestCoefficient.actual_angle_small hp17 hc F hsWindow
    have hu : realAngle F s ∈ Icc (-1/10 : ℝ) (1/10) :=
      ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
    have hv0 := (GlobalCrestCrossing.crossingCos_spec hk₀ hsFull).1
    have hv : crossingCos k₀ s ∈ Icc (-1/10 : ℝ) (1/10) :=
      ⟨hv0.1.le,hv0.2.le⟩
    have hzero : (normalizedReturn c p (circlePoint s (realAngle F s))).re = 0 := by
      change (normalizedReturn c p
        (circlePoint s (F.angle (radiusProjection s)))).re = 0
      rw [radiusProjection_eq hsFull]
      exact F.crossing ⟨s,hsFull⟩
    have ha := GlobalCrestCrossing.actual_tip_angle_error hp17 hc hk₀ hroot
      hsFull hu hzero
    have hlip := radialIntegrand_angle_lipschitz hsWindow hu hv
    change |radialIntegrand (realAngle F) s -
      radialIntegrand (crossingCos k₀) s| ≤ 32*|realAngle F s-crossingCos k₀ s| at hlip
    have hm := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 32)
    linarith only [hlip,hm]
  have hcommon : |(∫ s in (1/16 : ℝ)..r₀, radialIntegrand (realAngle F) s) -
      (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s)| ≤
      (7566720 : ℝ)*scale p*|r₀-1/16| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1/16 : ℝ)) (b := r₀) (C := (7566720 : ℝ)*scale p)
      (f := fun s => radialIntegrand (realAngle F) s -
        radialIntegrand (crossingCos k₀) s) (fun s hst => by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le hr₀.1] at hst
        exact hpoint s ⟨le_of_lt hst.1,hst.2⟩)
    rw [intervalIntegral.integral_sub hactual hmodel] at h
    simpa only [Real.norm_eq_abs] using h
  have hlength : r₀-(1/16 : ℝ) ≤ 1/200 := by linarith [hr₀.2]
  have hcommonUpper : (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (realAngle F) s) -
      (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s) ≤
      (37834 : ℝ)*scale p := by
    have hmul := mul_le_mul_of_nonneg_left hlength
      (show (0 : ℝ) ≤ (7566720 : ℝ)*scale p by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hr₀.1)] at hcommon
    linarith only [hmul,(abs_le.mp hcommon).2,hs]
  have htailPoint (s : ℝ) (hst : s ∈ Icc r₀ r) :
      radialIntegrand (realAngle F) s ≤ (16 : ℝ) := by
    have hsWindow : s ∈ radiusInterval :=
      ⟨hr₀.1.trans hst.1,hst.2.trans hr.2⟩
    have hu0 := GlobalCrestCoefficient.actual_angle_small hp17 hc F hsWindow
    have hu : realAngle F s ∈ Icc (-1/10 : ℝ) (1/10) :=
      ⟨by linarith [hu0.1],by linarith [hu0.2]⟩
    have hangle := arccos_one_le hu
    have hden : (1/16 : ℝ) ≤ s*Real.arccos (realAngle F s) := by
      have hm := mul_le_mul hsWindow.1 hangle
        (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith [hsWindow.1] : (0 : ℝ) ≤ s)
      nlinarith only [hm]
    have hdenpos : 0 < s*Real.arccos (realAngle F s) := by linarith only [hden]
    unfold radialIntegrand
    exact (div_le_iff₀ hdenpos).mpr (by nlinarith only [hden])
  have htailBound : (∫ s in r₀..r, radialIntegrand (realAngle F) s) ≤
      16*(r-r₀) := by
    have hm := intervalIntegral.integral_mono_on horder htail
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (16 : ℝ)) volume r₀ r)
      (fun s hst => htailPoint s hst)
    rw [intervalIntegral.integral_const] at hm
    simpa only [smul_eq_mul, mul_comm] using hm
  have hsum := intervalIntegral.integral_add_adjacent_intervals hactual htail
  linarith only [hcommonUpper,htailBound,hb.2,hsum,hs]

/-- New exponential *two-sided* pinching for the literal original-plane
four-return descendant family. The first inequality is the existing signed
geometric drift; the second is a new quantitative upper bound, including
the moving endpoint and all radii of the physical parent collar. -/
theorem actual_physical_descendant_modulus_exponential_pinching {p : ℕ}
    (hp : 100 ≤ p) {c k₀ r r₀ : ℝ}
    (hc : ActualTip p c) (hk₀ : k₀ ∈ parameterInterval)
    (hroot : relation k₀ = 0) (F : Family p c)
    (hr : r ∈ Icc (1/16 : ℝ) (133/2000)) (he : terminal F r = -1)
    (hr₀ : r₀ ∈ Icc (1/16 : ℝ) (133/2000))
    (he₀ : crestTerminal k₀ r₀ = -1) :
    (3/50 : ℝ)*scale p <
      (modulus (descendants (by omega) hc F r)).toReal -
        (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s) ∧
    (modulus (descendants (by omega) hc F r)).toReal -
        (∫ s in (1/16 : ℝ)..r₀, radialIntegrand (crossingCos k₀) s) <
          (40000 : ℝ)*scale p := by
  rw [descendants_width_eq_integral (by omega) hc
    (UniformCrestSupport.actual_strict_support (by omega) hc) F hr]
  exact ⟨actual_integral_signed_gap hp hc hk₀ hroot F hr he hr₀ he₀,
    actual_integral_gap_upper hp hc hk₀ hroot F hr he hr₀ he₀⟩


/-- The *canonical physical modulus ratio* is exponentially close to its
exact finite-period universal parent normalization. Both moduli here are
variational all-density path-family moduli of literal polynomial arcs,
not model energy surrogates.  This upgrades the modulus estimate to the
same selected maximal circular-collar ratio studied in F17. -/
theorem actual_physical_ratio_exponential_normalization {p : ℕ}
    (hp : 100 ≤ p) {c k₀ r r₀ : ℝ}
    (hc : ActualTip p c) (hk₀ : k₀ ∈ parameterInterval)
    (hroot : relation k₀ = 0) (F : Family p c)
    (hr : r ∈ Icc (1/16 : ℝ) (133/2000)) (he : terminal F r = -1)
    (hr₀ : r₀ ∈ Icc (1/16 : ℝ) (133/2000))
    (he₀ : crestTerminal k₀ r₀ = -1) :
    (3/50 : ℝ)*scale p *
        (2*Real.pi / Real.log (2-2/(p : ℝ))) <
      (modulus (descendants (by omega) hc F r)).toReal /
        (modulus (parentFamily c p)).toReal -
          (Real.log 2 / Real.log (2-2/(p : ℝ))) *
            fullModelCoefficient k₀ r₀ ∧
    (modulus (descendants (by omega) hc F r)).toReal /
        (modulus (parentFamily c p)).toReal -
          (Real.log 2 / Real.log (2-2/(p : ℝ))) *
            fullModelCoefficient k₀ r₀ <
      (40000 : ℝ)*scale p *
        (2*Real.pi / Real.log (2-2/(p : ℝ))) := by
  have hp17 : 17 ≤ p := by omega
  have hlog : 0 < Real.log (2-2/(p : ℝ)) :=
    (GlobalCrestCoefficient.parent_log_bounds hp17).1
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have htwopi : (2*Real.pi : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) Real.pi_ne_zero
  let I₀ : ℝ := ∫ s in (1/16 : ℝ)..r₀,
      radialIntegrand (crossingCos k₀) s
  have hcoefficient : fullModelCoefficient k₀ r₀ =
      (2*Real.pi / Real.log 2)*I₀ := by
    rfl
  have hparent :
      (modulus (parentFamily c p)).toReal =
        Real.log (2-2/(p : ℝ))/(2*Real.pi) := by
    rw [← parentWidth_eq_modulus hp17 hc, parentWidth_eq hp17 hc]
  have hnormalize :
      (modulus (descendants (by omega) hc F r)).toReal /
          (modulus (parentFamily c p)).toReal -
        (Real.log 2 / Real.log (2-2/(p : ℝ))) *
          fullModelCoefficient k₀ r₀ =
      ((modulus (descendants (by omega) hc F r)).toReal-I₀) *
        (2*Real.pi/Real.log (2-2/(p : ℝ))) := by
    rw [hparent, hcoefficient]
    field_simp [hlog.ne', hlog2, htwopi]
    ring
  rw [hnormalize]
  have hgap :=
    actual_physical_descendant_modulus_exponential_pinching hp hc
      hk₀ hroot F hr he hr₀ he₀
  change (3/50 : ℝ)*scale p <
      (modulus (descendants (by omega) hc F r)).toReal-I₀ ∧
    (modulus (descendants (by omega) hc F r)).toReal-I₀ <
      (40000 : ℝ)*scale p at hgap
  have hfactor : 0 < 2*Real.pi/Real.log (2-2/(p : ℝ)) :=
    div_pos (by positivity) hlog
  exact ⟨mul_lt_mul_of_pos_right hgap.1 hfactor,
    mul_lt_mul_of_pos_right hgap.2 hfactor⟩

end
end ActualCrestWidthDrift
