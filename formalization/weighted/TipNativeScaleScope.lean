import TipNinePhaseSaturation

/-!
# Source-index exclusion at the actual 3/9 direct-decoration tip

KL Decorations, Section 2.1 and Remark 2.1: the least positive escape
number m determines a reduced dyadic decoration label k/2^m.
Dudko Section 4.5: every positive satellite-copy index up to the
last virtual-copy index has a decoration different from 1/2;
the following satellite copy has label 1/2.

The physical escape test below uses the actual two-ray critical spine
of the accepted #155 G=f^3 puzzle, not a supplied block model. The
scope conclusion is about positive *copy indices*, not an exclusion
of Dudko's separately proposed n=0 near-neutral regime.
-/

namespace LoopsTipNativeScaleScope

open Set
open LoopsTipNinePhaseSaturation

noncomputable section

/-- The real trace of the least positive critical return leaving the
critical depth-one source spine. The time is in physical iterates. -/
def realEscapeTimes (c a : ℝ) (clock : ℕ) : Set ℕ :=
  {m | 0 < m ∧ R c (clock*m) 0 ∉ I a}

/-- The actual internal decoration stage has relative clock two for G,
hence physical clock six. Its first positive return leaves the spine. -/
theorem actual_internal_escape_one :
    IsLeast (realEscapeTimes tip aTip 6) 1 := by
  constructor
  · change 0 < (1:ℕ) ∧ R tip (6*1) 0 ∉ I aTip
    refine ⟨by decide,?_⟩
    intro hm
    change -aTip ≤ P tip 6 ∧ P tip 6 ≤ aTip at hm
    linarith [(source_critical_bounds tip tip_parameter).2.2.1,aTip_spec.2.1,hm.1]
  · intro m hm
    exact (show 0<m from hm.1)

def ambientAlpha : ℝ := (1-Real.sqrt (1-4*tip))/2

theorem actual_ambient_alpha_fixed : f tip ambientAlpha = ambientAlpha := by
  have hc := parameter_coarse tip tip_parameter
  have hsq := Real.sq_sqrt (show 0≤1-4*tip by linarith [hc.2])
  unfold ambientAlpha f
  nlinarith only [hsq]

theorem actual_ambient_radius_range : 0 < -ambientAlpha ∧ -ambientAlpha < 1 := by
  have hc := parameter_coarse tip tip_parameter
  have hsq := Real.sq_sqrt (show 0≤1-4*tip by linarith [hc.2])
  have hs := Real.sqrt_nonneg (1-4*tip)
  have hlo : 1<Real.sqrt (1-4*tip) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+Real.sqrt (1-4*tip) by linarith)]
  have hhi : Real.sqrt (1-4*tip)<3 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤Real.sqrt (1-4*tip)+3 by linarith)]
  unfold ambientAlpha
  constructor <;> linarith

theorem actual_ambient_escape_one :
    IsLeast (realEscapeTimes tip (-ambientAlpha) 2) 1 := by
  constructor
  · change 0 < (1:ℕ) ∧ R tip (2*1) 0 ∉ I (-ambientAlpha)
    refine ⟨by decide,?_⟩
    have hc := parameter_coarse tip tip_parameter
    have hP : 1<P tip 2 := by
      simp [P,R,f]
      nlinarith [hc.1,mul_nonneg (show 0≤ -tip-7/4 by linarith [hc.2])
        (show 0≤ -tip+7/4 by linarith [hc.2])]
    intro hm
    change -(-ambientAlpha) ≤ P tip 2 ∧ P tip 2 ≤ -ambientAlpha at hm
    linarith [actual_ambient_radius_range.2,hm.2]
  · intro m hm
    exact (show 0<m from hm.1)

/-- The reduced dyadic labels of KL Remark 2.1. Their denominator is
computed from the least escape time, not chosen as an output label.
The separate limb index is necessarily 1 for rotation denominator 2. -/
def decorationLabels (times : Set ℕ) : Set (ℕ × ℕ) :=
  {l | ∃ m k : ℕ, IsLeast times m ∧ 0<k ∧ k<2^m ∧ k%2=1 ∧ l=(k,2^m)}

theorem labels_of_escape_one (times : Set ℕ) (h : IsLeast times 1) :
    decorationLabels times = {(1,2)} := by
  ext l
  constructor
  · rintro ⟨m,k,hm,hk,hbound,_,rfl⟩
    have hme : m=1 := le_antisymm (hm.2 h.1) (h.2 hm.1)
    subst m
    norm_num at hbound
    have hke : k=1 := by omega
    subst k
    norm_num
  · intro hl
    have he : l=(1,2) := hl
    subst l
    exact ⟨1,1,h,by decide,by decide,by decide,rfl⟩

theorem actual_internal_half_decoration :
    decorationLabels (realEscapeTimes tip aTip 6) = {(1,2)} :=
  labels_of_escape_one _ actual_internal_escape_one

theorem actual_ambient_half_decoration :
    decorationLabels (realEscapeTimes tip (-ambientAlpha) 2) = {(1,2)} :=
  labels_of_escape_one _ actual_ambient_escape_one

/-- The first source label for each of the two actual puzzles forces
the last positive virtual-copy index to be zero. In Dudko Section 4.5
all indices 1,...,n have non-half decorations, whereas n+1 has a
half decoration. No condition on later stages or on any proposed
carrier can alter this first-copy obstruction. -/
theorem actual_positive_virtual_copy_exclusion
    (labels : ℕ → ℕ × ℕ) (n : ℕ)
    (hfirst : labels 1∈decorationLabels (realEscapeTimes tip aTip 6) ∨
      labels 1∈decorationLabels (realEscapeTimes tip (-ambientAlpha) 2))
    (hsmall : ∀ s : ℕ, 0<s → s≤n → labels s≠(1,2)) :
    n=0 ∧ ∀ s : ℕ, 0<s → ¬ s≤n := by
  have hhalf : labels 1=(1,2) := by
    rcases hfirst with h | h
    · rw [actual_internal_half_decoration] at h
      exact h
    · rw [actual_ambient_half_decoration] at h
      exact h
  have hn : n=0 := by
    by_contra hn
    exact hsmall 1 (by decide) (by omega) hhalf
  refine ⟨hn,?_⟩
  intro s hs hsn
  omega

/-- Retiming the actual compact internal rooted package to its ambient
G clock cannot be its old binary cylinder shift: zero has no inverse
inside the entire old spine at that clock. This is a physical
distinction from the separate near-neutral index-zero case. -/
theorem actual_G_clock_not_rooted_shift :
    (0:ℝ)∈U tip aTip ∧ (0:ℝ)∉R tip 3 '' U tip aTip ∧
      U tip aTip⊆R tip 6 '' U tip aTip := by
  have h0 : (0:ℝ)∈U tip aTip :=
    K_subset_U tip aTip (K_in_spine tip aTip tip_parameter aTip_spec.1)
      (K_contains_zero tip tip_parameter)
  refine ⟨h0,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    have h := G_spine_image_lower tip aTip tip_parameter aTip_spec x
      (U_subset_spine tip aTip hx)
    rw [he] at h
    linarith [aTip_spec.1]
  · rw [six_image_U tip aTip tip_parameter aTip_spec]
    exact subset_union_left

/-- Every proposed carrier of the complete physical nine-phase packet
escapes the central internal G target. This obstruction is not tied
to the chosen eighteenth-preimage enlargement. -/
theorem actual_full_packet_escapes_internal_target (A : Set ℂ)
    (hA : Complex.ofReal '' S tip aTip⊆A) :
    ¬ A⊆Metric.ball (0:ℂ) (1/4) := by
  have hc := parameter_coarse tip tip_parameter
  have htip : (tip:ℂ)∈A := hA
    ⟨tip,(core_endpoints_in_S tip aTip tip_parameter aTip_spec).1,rfl⟩
  intro h
  have hb := Metric.mem_ball.mp (h htip)
  rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (show tip<0 by linarith [hc.2])] at hb
  linarith [hc.2]

end
end LoopsTipNativeScaleScope
