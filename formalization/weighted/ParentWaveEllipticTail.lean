import ParentWavePhysicalChart
import ParentWaveEllipticInfinity
import ParentWavePhysicalInverse

/-!
# Quantitative decay of the literal elliptic chart at infinity

Analytic regularity in the actual inverse quadrant coordinate gives a
linear remainder there. Squaring back to the original slit plane gives
the inverse-square-root tail needed to retain bounded physical leaves.
-/

namespace ParentWaveEllipticTail

open Set Complex Filter Metric
open scoped Topology
open ParentWaveElliptic ParentWaveEllipticSides ParentWavePhysicalChart
open ParentWaveRectangle ParentWaveBoundaryInverse

noncomputable section

theorem primitive_inverse_tail (B C : ℝ) {G : ℂ → ℂ}
    (hG : ∀ t ∈ quadrant, HasDerivAt G (differential B C t) t) :
    ∃ L : ℂ, ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧
      ∀ z ∈ quadrant, R < ‖z‖ → dist (G z) L ≤ K/‖z‖ := by
  obtain ⟨r,hr,A,hA,hEq⟩ := primitive_extends_at_infinity B C hG
  have hd : DifferentiableAt ℂ A 0 :=
    (hA 0 (mem_ball_self hr)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨K,hK,hbound⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  have hη : 0 < min r δ := lt_min hr hδ
  refine ⟨A 0,K,hK,(min r δ)⁻¹,inv_pos.mpr hη,?_⟩
  intro z hz hzR
  have hz0 : z ≠ 0 := by
    intro he
    simpa [he] using hz.1
  have hsmall : ‖z⁻¹‖ < min r δ := by
    rw [norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hz0) hη).mpr hzR
  have hball : z⁻¹ ∈ ball (0:ℂ) r := by
    simpa only [mem_ball,dist_zero_right] using hsmall.trans_le (min_le_left _ _)
  have he : G z = A z⁻¹ := by
    simpa only [inv_inv] using hEq ⟨hball,inv_mem_fourthQuadrant hz⟩
  rw [he,dist_eq_norm]
  have hb := hδbound (show dist z⁻¹ 0 < δ by
    simpa only [dist_zero_right] using hsmall.trans_le (min_le_right _ _))
  simpa only [sub_zero,norm_inv,div_eq_mul_inv] using hb

theorem uniformLimit_of_inverse_tail {G : ℂ → ℂ} {U : Set ℂ} {L : ℂ}
    {K R : ℝ} (_hK : 0 < K) (hR : 0 < R)
    (hbound : ∀ z ∈ U, R < ‖z‖ → dist (G z) L ≤ K/‖z‖) :
    UniformLimitAtInfinity G U L := by
  intro ε hε
  refine ⟨max R (K/ε),?_⟩
  intro z hz hfar
  have hnorm : 0 < ‖z‖ := hR.trans ((le_max_left _ _).trans_lt hfar)
  apply (hbound z hz ((le_max_left _ _).trans_lt hfar)).trans_lt
  apply (div_lt_iff₀ hnorm).mpr
  have he := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hfar)
  nlinarith only [he]

theorem inverse_tail_closure {G : ℂ → ℂ} {U : Set ℂ} {L : ℂ}
    {K R : ℝ} (hR : 0 < R) (hc : ContinuousOn G (closure U))
    (hbound : ∀ z ∈ U, R < ‖z‖ → dist (G z) L ≤ K/‖z‖) :
    ∀ z ∈ closure U, R < ‖z‖ → dist (G z) L ≤ K/‖z‖ := by
  intro z hz hzR
  obtain ⟨u,hu,huz⟩ := mem_closure_iff_seq_limit.mp hz
  have hwithin : Tendsto u atTop (𝓝[closure U] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨huz,Eventually.of_forall fun n => subset_closure (hu n)⟩
  have hgu := (hc z hz).tendsto.comp hwithin
  have hdist : Tendsto (fun n => dist (G (u n)) L) atTop (𝓝 (dist (G z) L)) :=
    hgu.dist tendsto_const_nhds
  have hquot : Tendsto (fun n => K/‖u n‖) atTop (𝓝 (K/‖z‖)) :=
    tendsto_const_nhds.div huz.norm (ne_of_gt (hR.trans hzR))
  apply le_of_tendsto_of_tendsto hdist hquot
  have hfar : ∀ᶠ n in atTop, R < ‖u n‖ :=
    huz.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds hzR)
  exact hfar.mono fun n hn => hbound (u n) (hu n) hn

theorem closed_primitive_inverse_tail (B C : ℝ) {G : ℂ → ℂ}
    (hG : ∀ t ∈ quadrant, HasDerivAt G (differential B C t) t)
    (hc : ContinuousOn G (closure quadrant)) :
    ∃ L : ℂ, ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧
      UniformLimitAtInfinity G (closure quadrant) L ∧
      ∀ z ∈ closure quadrant, R < ‖z‖ → dist (G z) L ≤ K/‖z‖ := by
  obtain ⟨L,K,hK,R,hR,hbound⟩ := primitive_inverse_tail B C hG
  have hb := inverse_tail_closure hR hc hbound
  exact ⟨L,K,hK,R,hR,uniformLimit_of_inverse_tail hK hR hb,hb⟩

private theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z :=
  Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)

/-- The decay is stated in the original physical coordinate and for
the actual translated primitive, including its two real boundary sides. -/
theorem physical_forward_tail (a B C : ℝ) {E : ℂ → ℂ}
    (hE : ∀ t ∈ quadrant, HasDerivAt E (differential B C t) t)
    (hc : ContinuousOn E (closure quadrant)) :
    ∃ L : ℂ, ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧
      UniformLimitAtInfinity E (closure quadrant) L ∧
      ∀ z ∈ closedUpperHalfPlane, R < ‖z‖ →
        dist (forward a B E z) (L-offset B E) ≤ K/Real.sqrt ‖z‖ := by
  obtain ⟨L,K,hK,R,hR,hinfty,hbound⟩ := closed_primitive_inverse_tail B C hE hc
  refine ⟨L,2*K,by positivity,2*|a|+2*R^2+1,by positivity,hinfty,?_⟩
  intro z hz hfar
  let t := Complex.sqrt (z-(a:ℂ))
  have ht : t ∈ closure quadrant := sqrt_sub_mem_closed a hz
  have hnormsq : ‖t‖^2 = ‖z-(a:ℂ)‖ := by
    rw [← norm_pow]
    exact congrArg norm (sqrt_sq _)
  have htri : ‖z‖ ≤ ‖z-(a:ℂ)‖+|a| := by
    have hh := norm_add_le (z-(a:ℂ)) (a:ℂ)
    simpa only [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] using hh
  have htR : R < ‖t‖ := by
    nlinarith only [hfar,htri,hnormsq,abs_nonneg a,norm_nonneg t,sq_nonneg R]
  have hzp : 0 < ‖z‖ := by
    nlinarith only [hfar,abs_nonneg a,sq_nonneg R]
  have hsp : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr hzp
  have hroot : Real.sqrt ‖z‖ ≤ 2*‖t‖ := by
    have hs := Real.sq_sqrt (norm_nonneg z)
    nlinarith only [hs,hfar,htri,hnormsq,Real.sqrt_nonneg ‖z‖,norm_nonneg t,sq_nonneg R]
  have hb := hbound t ht htR
  change dist (E t-offset B E) (L-offset B E) ≤ _
  rw [dist_sub_right]
  apply hb.trans
  apply (div_le_div_iff₀ (hR.trans htR) hsp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hroot hK.le]


/-- Every row separated from the infinite corner by the tail budget
has its complete physical inverse, including both vertical endpoints,
strictly inside the prescribed Euclidean disk. -/
theorem physicalInverse_mem_ball_of_row (a b c : ℝ) (hab : a < b) (hbc : b < c)
    {E : ℂ → ℂ} {L : ℂ} {K R₀ R : ℝ}
    (hE : ∀ t ∈ quadrant, HasDerivAt E (differential (b-a) (c-a) t) t)
    (hc : ContinuousOn E (closure quadrant))
    (hinfty : UniformLimitAtInfinity E (closure quadrant) L)
    (hK : 0 < K) (hR₀ : 0 < R₀) (hR : R₀ < R)
    (htail : ∀ z ∈ closedUpperHalfPlane, R₀ < ‖z‖ →
      dist (forward a (b-a) E z) (L-offset (b-a) E) ≤ K/Real.sqrt ‖z‖)
    {w : ℂ}
    (hw : w.re ∈ Icc 0 (width (b-a) E) ∧
      w.im ∈ Ioo (-height (b-a) (c-a) E + K/Real.sqrt R) 0) :
    ParentWavePhysicalInverse.physicalInverse a (b-a) E w ∈ ball (0:ℂ) R := by
  have hB := sub_pos.mpr hab
  have hBC := sub_lt_sub_right hbc a
  have hRp := hR₀.trans hR
  have hδ : 0 < K/Real.sqrt R := div_pos hK (Real.sqrt_pos.mpr hRp)
  have hws : w ∈ ParentWavePhysicalInverse.strip (b-a) (c-a) E := by
    exact ⟨hw.1,by constructor <;> linarith [hw.2.1,hw.2.2]⟩
  let z := ParentWavePhysicalInverse.physicalInverse a (b-a) E w
  have hz : z ∈ closedUpperHalfPlane :=
    ParentWavePhysicalInverse.physicalInverse_mem_closed a (b-a) (c-a) hB hBC hE hc hinfty hws
  have hf : forward a (b-a) E z = w :=
    ParentWavePhysicalInverse.forward_physicalInverse a (b-a) (c-a) hB hBC hE hc hinfty hws
  change dist z 0 < R
  rw [dist_zero_right]
  by_contra hn
  have hnorm : R ≤ ‖z‖ := le_of_not_gt hn
  have hb := htail z hz (hR.trans_le hnorm)
  have hbudget : K/Real.sqrt ‖z‖ ≤ K/Real.sqrt R :=
    div_le_div_of_nonneg_left hK.le (Real.sqrt_pos.mpr hRp) (Real.sqrt_le_sqrt hnorm)
  have hdist : dist w (L-offset (b-a) E) ≤ K/Real.sqrt R := by
    rw [hf] at hb
    exact hb.trans hbudget
  have hcorner := ParentWaveEllipticImage.infinity_corner (b-a) (c-a) hB hBC
    hE hc (fun _ _ => rfl) hinfty
  have hLi : (L-offset (b-a) E).im = -height (b-a) (c-a) E := by
    simp only [Complex.sub_im,offset,height,hcorner.2]
    ring
  have hvertical : w.im-(L-offset (b-a) E).im ≤ dist w (L-offset (b-a) E) := by
    simpa only [dist_eq_norm,Complex.sub_im] using Complex.im_le_norm (w-(L-offset (b-a) E))
  rw [hLi] at hvertical
  linarith [hw.2.1]

end
end ParentWaveEllipticTail

