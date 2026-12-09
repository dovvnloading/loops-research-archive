import ParentWaveIdealBanks
import Mathlib.Topology.Homeomorph.Defs

/-! # The literal slit surface and its single boundary circle -/

namespace ParentWaveSlitCompletion
open Set Complex MarkedSlitTransport ParentWaveIdealBanks
open scoped Topology
noncomputable section

def openSurface (M : Marking) : Set (ℂ × ℝ) :=
  {p | p ∈ completion M ∧ p.1 ∉ M.slit}

def boundary (M : Marking) : Set (ℂ × ℝ) :=
  {p | p ∈ completion M ∧ p.1 ∈ M.slit}

/-- The open part of the independently defined completion is exactly the
original physical slit surface, by a trace-preserving homeomorphism. -/
def openSurfaceHomeomorph (M : Marking) : ↥(M.slitᶜ) ≃ₜ (openSurface M) where
  toFun z := ⟨graph M z,graph_mem_completion M z,z.2⟩
  invFun p := ⟨p.1.1,p.2.2⟩
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (height_unique_off_slit M p.2.2 p.2.1).symm
  continuous_toFun := (graph_continuousOn M).restrict.subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem boundary_ellipse (M : Marking) (p : ℂ × ℝ) :
    p ∈ boundary M ↔ p.1.im = 0 ∧ p.1.re ∈ Icc M.left M.right ∧
      p.2^2 = (p.1.re-M.left)*(M.right-p.1.re) := by
  have he (hi : p.1.im = 0) : p.1 = (p.1.re:ℂ) := by
    apply Complex.ext <;> simp [hi]
  constructor
  · rintro ⟨hp,hslit⟩
    refine ⟨hslit.1,hslit.2,?_⟩
    have hr : radicand M p.1 = (p.1.re-M.left)*(M.right-p.1.re) := by
      rw [he hslit.1,radicand_real M hslit.2]
      simp only [Complex.ofReal_re]
    exact hp.1.trans hr
  · rintro ⟨hi,hx,hv⟩
    refine ⟨⟨?_,by simp [hi]⟩,hi,hx⟩
    rw [he hi,radicand_real M hx]
    exact hv

def circleCoordinates (M : Marking) (p : ℂ × ℝ) : ℂ :=
  ⟨(2*p.1.re-M.left-M.right)/(M.right-M.left),2*p.2/(M.right-M.left)⟩

def physicalCoordinates (M : Marking) (w : ℂ) : ℂ × ℝ :=
  ((((M.left+M.right)/2+(M.right-M.left)/2*w.re:ℝ):ℂ),
    (M.right-M.left)/2*w.im)

theorem marking_gap_pos (M : Marking) : 0 < M.right-M.left :=
  sub_pos.mpr (M.left_lt_first.trans (M.first_lt_second.trans M.second_lt_right))

theorem circleCoordinates_mem (M : Marking) {p : ℂ × ℝ} (hp : p ∈ boundary M) :
    circleCoordinates M p ∈ Metric.sphere (0:ℂ) 1 := by
  obtain ⟨hi,hx,hv⟩ := (boundary_ellipse M p).mp hp
  rw [Metric.mem_sphere,dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp [circleCoordinates]
  field_simp [(marking_gap_pos M).ne']
  nlinarith only [hv]

theorem physicalCoordinates_mem (M : Marking) {w : ℂ}
    (hw : w ∈ Metric.sphere (0:ℂ) 1) : physicalCoordinates M w ∈ boundary M := by
  have hn : ‖w‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
  have hr := Complex.abs_re_le_norm w
  rw [hn] at hr
  have hr' := abs_le.mp hr
  have hs : w.re^2+w.im^2 = 1 := by
    have h := Complex.sq_norm w
    rw [hn,Complex.normSq_apply] at h
    nlinarith only [h]
  apply (boundary_ellipse M _).mpr
  simp only [physicalCoordinates,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨trivial,⟨?_,?_⟩,?_⟩
  · nlinarith [marking_gap_pos M]
  · nlinarith [marking_gap_pos M]
  · linear_combination ((M.right-M.left)/2)^2 * hs

theorem physical_circle_inverse (M : Marking) {p : ℂ × ℝ} (hp : p ∈ boundary M) :
    physicalCoordinates M (circleCoordinates M p) = p := by
  obtain ⟨hi,hx,hv⟩ := (boundary_ellipse M p).mp hp
  apply Prod.ext
  · apply Complex.ext
    · dsimp [physicalCoordinates,circleCoordinates]
      field_simp [(marking_gap_pos M).ne']
      ring
    · simpa [physicalCoordinates] using hi.symm
  · dsimp [physicalCoordinates,circleCoordinates]
    field_simp [(marking_gap_pos M).ne']

theorem circle_physical_inverse (M : Marking) (w : ℂ) :
    circleCoordinates M (physicalCoordinates M w) = w := by
  apply Complex.ext <;> dsimp [physicalCoordinates,circleCoordinates]
  · field_simp [(marking_gap_pos M).ne']
    ring
  · field_simp [(marking_gap_pos M).ne']

/-- The doubled slit is one genuine topological circle, including both tips. -/
def boundaryHomeomorph (M : Marking) : (boundary M) ≃ₜ Metric.sphere (0:ℂ) 1 where
  toFun p := ⟨circleCoordinates M p,circleCoordinates_mem M p.2⟩
  invFun w := ⟨physicalCoordinates M w,physicalCoordinates_mem M w.2⟩
  left_inv p := Subtype.ext (physical_circle_inverse M p.2)
  right_inv w := Subtype.ext (circle_physical_inverse M w)
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp [circleCoordinates]
    change Continuous (fun p : boundary M => Complex.equivRealProdCLM.symm
      ((2*(p:ℂ × ℝ).1.re-M.left-M.right)/(M.right-M.left),
        2*(p:ℂ × ℝ).2/(M.right-M.left)))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    dsimp [physicalCoordinates]
    fun_prop

end
end ParentWaveSlitCompletion

