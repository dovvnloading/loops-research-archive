import H3NormalizedOrbitBudget
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Construct the inverse disk from the actual orbit budget

This uses a boundary barrier and the open mapping theorem, rather
than assuming that the declared target disk has a univalent lift. -/

namespace H3BudgetInverseDisk

open Set Function Filter
open scoped Topology
open H3NormalizedOrbitBudget
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus
open LoopsQuadraticCriticalFiberCensus

noncomputable section

def sourceDisk : Set ℂ := Metric.ball 0 2
def targetDisk : Set ℂ := Metric.ball 0 (3/2)
def unitClosed : Set ℂ := Metric.closedBall 0 1

theorem perturb_injOn (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100) :
    InjOn (perturbIter b n) (Metric.closedBall (0:ℂ) 2) := by
  intro z hz w hw he
  have hz' : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have hw' : ‖w‖ ≤ 2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hw
  have hl := (perturb_two_sided b n h z w hz' hw').1
  rw [he,sub_self,norm_zero] at hl
  have hzero : ‖z-w‖ = 0 := by linarith [norm_nonneg (z-w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem perturb_deriv_ne_zero (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100)
    (z : ℂ) (hz : z ∈ sourceDisk) : deriv (perturbIter b n) z ≠ 0 := by
  have he : ∀ᶠ w in 𝓝 z,
      ‖(perturbIter b n w-w)-(perturbIter b n z-z)‖ ≤ (1/4)*‖w-z‖ := by
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ sourceDisk := Metric.isOpen_ball.mem_nhds hz
    filter_upwards [hmem] with w hw
    have hw' : ‖w‖ ≤ 2 := (show ‖w‖ < 2 by
      simpa [sourceDisk,Metric.mem_ball,dist_zero_right] using hw).le
    have hz' : ‖z‖ ≤ 2 := (show ‖z‖ < 2 by
      simpa [sourceDisk,Metric.mem_ball,dist_zero_right] using hz).le
    exact perturb_deviation_lip b n h w z hw' hz'
  have hd := norm_deriv_le_of_lip' (by norm_num : (0:ℝ) ≤ 1/4) he
  have heq : deriv (fun w => perturbIter b n w-w) z =
      deriv (perturbIter b n) z-1 :=
    ((perturb_analytic b n z).differentiableAt.hasDerivAt.sub (hasDerivAt_id z)).deriv
  intro hzero
  rw [heq,hzero,zero_sub,norm_neg,norm_one] at hd
  norm_num at hd

theorem perturb_image_contains_disk (b : ℕ → ℂ) (n : ℕ)
    (h : budget b n ≤ 1/100) : targetDisk ⊆ perturbIter b n '' sourceDisk := by
  let p := perturbIter b n
  let U := sourceDisk
  let V := targetDisk
  have h0 : p 0 = 0 := perturb_zero b n
  have hU : IsOpen U := Metric.isOpen_ball
  have hopen : IsOpen (p '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [← (perturb_analytic b n z).hasStrictDerivAt.map_nhds_eq
      (perturb_deriv_ne_zero b n h z hz)]
    exact Filter.mem_map.mpr (Filter.mem_of_superset (hU.mem_nhds hz)
      fun w hw => ⟨w,hw,rfl⟩)
  have hcont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z => (perturb_analytic b n z).continuousAt
  have hcompact : IsCompact (p '' Metric.closedBall (0:ℂ) 2) :=
    (isCompact_closedBall _ _).image hcont
  have hclosure : closure (p '' U) ⊆ p '' Metric.closedBall (0:ℂ) 2 :=
    hcompact.isClosed.closure_subset_iff.mpr (image_mono Metric.ball_subset_closedBall)
  have hrel : closure (p '' U) ∩ V ⊆ p '' U := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := hclosure hw.1
    have hz' : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    have hv' : ‖p z‖ < 3/2 := by simpa [V,targetDisk,Metric.mem_ball,dist_zero_right] using hw.2
    have hl := (perturb_two_sided b n h z 0 hz' (by simp)).1
    change (3/4)*‖z-0‖ ≤ ‖p z-p 0‖ at hl
    rw [h0,sub_zero,sub_zero] at hl
    have hz2 : z ∈ U := by
      rw [show U = Metric.ball (0:ℂ) 2 by rfl,Metric.mem_ball,dist_zero_right]
      linarith
    exact ⟨z,hz2,rfl⟩
  have hhit : (V ∩ p '' U).Nonempty :=
    ⟨0,by simp [V,targetDisk],⟨0,by simp [U,sourceDisk],h0⟩⟩
  have hV : IsPreconnected V := (convex_ball (0:ℂ) (3/2)).isPreconnected
  exact hV.subset_of_closure_inter_subset hopen hhit hrel

/-- Actual analytic inverse on a larger open disk. The closed unit
disk is safely inside the target domain. The numerical bounds are
uniform in the orbit depth. -/
theorem budget_inverse_disk (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g targetDisk ∧ g 0 = 0 ∧
      MapsTo g targetDisk sourceDisk ∧
      RightInvOn g (perturbIter b n) targetDisk ∧
      LeftInvOn g (perturbIter b n) sourceDisk ∧
      (∀ w ∈ unitClosed, ∀ v ∈ unitClosed, ‖g w-g v‖ ≤ 2*‖w-v‖ ∧
        (1/2)*‖w-v‖ ≤ ‖g w-g v‖) := by
  let p := perturbIter b n
  let g := Function.invFunOn p sourceDisk
  have hi : InjOn p sourceDisk :=
    (perturb_injOn b n h).mono Metric.ball_subset_closedBall
  have honto : SurjOn p sourceDisk (p '' sourceDisk) := fun _ hw => hw
  have hleft : LeftInvOn g p sourceDisk := hi.leftInvOn_invFunOn
  have hmap : MapsTo g (p '' sourceDisk) sourceDisk := honto.mapsTo_invFunOn
  have hright : RightInvOn g p (p '' sourceDisk) := honto.rightInvOn_invFunOn
  have hcover := perturb_image_contains_disk b n h
  have hm : MapsTo g targetDisk sourceDisk := fun _ hw => hmap (hcover hw)
  have hr : RightInvOn g p targetDisk := fun _ hw => hright (hcover hw)
  have h0 : p 0 = 0 := perturb_zero b n
  have hg0 : g 0 = 0 := by
    have he := hleft (show (0:ℂ) ∈ sourceDisk by simp [sourceDisk])
    rwa [h0] at he
  have hga : AnalyticOnNhd ℂ g targetDisk := by
    have hd : DifferentiableOn ℂ g targetDisk := by
      intro w hw
      let z := g w
      have hz : z ∈ sourceDisk := hm hw
      have hzw : p z = w := hr hw
      have hloc : ∀ᶠ y in 𝓝 z, g (p y) = y :=
        Filter.Eventually.mono
          (show ∀ᶠ y in 𝓝 z, y ∈ sourceDisk from Metric.isOpen_ball.mem_nhds hz)
          (fun _ hy => hleft hy)
      have hder := ((perturb_analytic b n z).hasStrictDerivAt.to_local_left_inverse
        (perturb_deriv_ne_zero b n h z hz) hloc).hasDerivAt
      rw [show perturbIter b n z = w from hzw] at hder
      exact hder.differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd Metric.isOpen_ball
  refine ⟨g,hga,hg0,hm,hr,hleft,?_⟩
  intro w hw v hv
  have hsub : unitClosed ⊆ targetDisk :=
    Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 3/2)
  have hz : ‖g w‖ ≤ 2 := (show ‖g w‖ < 2 by
    simpa [sourceDisk,Metric.mem_ball,dist_zero_right] using hm (hsub hw)).le
  have hz' : ‖g v‖ ≤ 2 := (show ‖g v‖ < 2 by
    simpa [sourceDisk,Metric.mem_ball,dist_zero_right] using hm (hsub hv)).le
  have ht := perturb_two_sided b n h (g w) (g v) hz hz'
  change (3/4)*‖g w-g v‖ ≤ ‖p (g w)-p (g v)‖ ∧
    ‖p (g w)-p (g v)‖ ≤ (5/4)*‖g w-g v‖ at ht
  rw [hr (hsub hw),hr (hsub hv)] at ht
  exact ⟨by linarith [ht.1,norm_nonneg (g w-g v)],
    by linarith [ht.2,norm_nonneg (g w-g v)]⟩

end
end H3BudgetInverseDisk
