import H3BudgetInverseDisk
import H3NormalizedReturnReconstruction

/-! # Identify the constructed inverse with the actual selected component

The normalization and source component are input data. The construction
does not choose a different return component to obtain the estimates.
-/

namespace H3BudgetActualSelectedReturn

open Set Function Filter
open scoped Topology
open H3NormalizedOrbitBudget H3BudgetInverseDisk
open H3NormalizedReturnAtlas H3NormalizedReturnReconstruction
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus
open LoopsQuadraticCriticalFiberCensus

noncomputable section

/-- The full power preimage of a connected open neighborhood of zero
is connected for local degrees one and two. -/
theorem power_preimage_preconnected (d : ℕ) (hd : d = 1 ∨ d = 2)
    (W : Set ℂ) (ho : IsOpen W) (hc : IsPreconnected W) (h0 : (0:ℂ) ∈ W) :
    IsPreconnected ((fun z : ℂ => z^d) ⁻¹' W) := by
  rcases hd with rfl | rfl
  · rw [show (fun z : ℂ => z^1) = id by funext z; simp]
    simpa using hc
  · let F := fun z : ℂ => z^2
    let U := F ⁻¹' W
    have hFo : IsOpenMap F := by simpa only [add_zero] using quadratic_open (0:ℂ)
    have hFp : IsProperMap F := power_proper 2 (Or.inr rfl)
    have hFc : Continuous F := continuous_id.pow 2
    have hU : IsOpen U := ho.preimage hFc
    have hU0 : (0:ℂ) ∈ U := by simpa [U,F] using h0
    have hsub : U ⊆ connectedComponentIn U (0:ℂ) := by
      intro z hz
      have hi := localized_component_image F U W hFo hFp.isClosedMap hU hc
        (fun _ hw => hw) (fun _ hw => hw.2) z hz
      have hh : (0:ℂ) ∈ F '' connectedComponentIn U z := hi.symm ▸ h0
      obtain ⟨w,hw,hw0⟩ := hh
      have hwsq : w^2 = 0 := hw0
      have hwz : w = 0 := by
        by_contra h
        exact (pow_ne_zero 2 h) hwsq
      rw [hwz] at hw
      exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn hw
        (connectedComponentIn_subset U z)) (mem_connectedComponentIn hz)
    have he : U = connectedComponentIn U 0 :=
      Subset.antisymm hsub (connectedComponentIn_subset U 0)
    change IsPreconnected U
    rw [he]
    exact isPreconnected_connectedComponentIn

/-- Given a declared normalized return with the exact perturbation
formula and canonical source component, construct the actual inverse
power chart on that component. -/
theorem budget_realizes_selected_component (R : SelectedReturn)
    (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100)
    (hdepth : 0 < R.depth) (ha : R.sourceScale ≠ 0) (hb : R.targetScale ≠ 0)
    (hd : R.degree = 1 ∨ R.degree = 2)
    (hmap : ∀ z, R.map z = perturbIter b n (z^R.degree))
    (hsource : R.source = connectedComponentIn (R.map ⁻¹' openDisk) 0) :
    ∃ f : DiskFunction, R.realizes f ∧ f ∈ diskBounds 2 (1/2) := by
  let p := perturbIter b n
  let d := R.degree
  obtain ⟨g,hga,hg0,hgm,hgr,hgl,hglip⟩ := budget_inverse_disk b n h
  have hsub : Metric.closedBall (0:ℂ) 1 ⊆ targetDisk :=
    Metric.closedBall_subset_ball (by norm_num : (1:ℝ)<3/2)
  have hcont : Continuous (fun z : ClosedDisk => g (z:ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hga _ (hsub z.property)).continuousAt.comp continuous_subtype_val.continuousAt
  letI : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : DiskFunction :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z => g (z:ℂ),hcont⟩
  have hf (w : ClosedDisk) : f w = g w := rfl
  have hfext (w : ℂ) (hw : w ∈ openDisk) : diskExtend f w = g w := by
    let w' : ClosedDisk := ⟨w,Metric.ball_subset_closedBall hw⟩
    exact (diskExtend_coe f w').trans (hf w')
  have hf0 : f diskZero = 0 := hg0
  have hfan : AnalyticOnNhd ℂ (diskExtend f) openDisk := by
    intro w hw
    have hwt : w ∈ targetDisk := hsub (Metric.ball_subset_closedBall hw)
    exact (hga w hwt).congr (Filter.Eventually.mono
      (show ∀ᶠ v in 𝓝 w, v ∈ openDisk from Metric.isOpen_ball.mem_nhds hw)
      (fun v hv => (hfext v hv).symm))
  have hfbound : f ∈ diskBounds 2 (1/2) := by
    refine ⟨hf0,?_⟩
    intro u v
    have hh := hglip (u:ℂ) u.property (v:ℂ) v.property
    simpa only [hf,Subtype.dist_eq,dist_eq_norm] using hh
  let W := g '' openDisk
  let U := (fun z : ℂ => z^d) ⁻¹' W
  have hUeq : U = powerSource d f := by
    ext z
    constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨w,hw,(hfext w hw).trans he⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨w,hw,(hfext w hw).symm.trans he⟩
  obtain ⟨hUo,hU0,_,_,_,_⟩ := power_return_reconstruction d hd f 2 (1/2)
    (by norm_num) hfbound hfan
  have hUo' : IsOpen U := hUeq ▸ hUo
  have hU0' : (0:ℂ) ∈ U := hUeq ▸ hU0
  have hWo : IsOpen W := by
    have he : W = diskExtend f '' openDisk := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w,hw,hfext w hw⟩
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w,hw,(hfext w hw).symm⟩
    rw [he]
    exact (disk_analytic_inverse f 2 (1/2) (by norm_num) hfbound hfan).1
  have hWc : IsPreconnected W :=
    ((convex_ball (0:ℂ) 1).isPreconnected).image g
      (fun w hw => (hga w (hsub (Metric.ball_subset_closedBall hw))).continuousAt.continuousWithinAt)
  have hW0 : (0:ℂ) ∈ W := ⟨0,by simp [openDisk],hg0⟩
  have hUc : IsPreconnected U := power_preimage_preconnected d hd W hWo hWc hW0
  have hUdesc (z : ℂ) :
      z ∈ U ↔ z^d ∈ sourceDisk ∧ R.map z ∈ openDisk := by
    constructor
    · rintro ⟨w,hw,he⟩
      have hw' : w ∈ targetDisk := hsub (Metric.ball_subset_closedBall hw)
      change g w = z^d at he
      refine ⟨by rw [← he]; exact hgm hw',?_⟩
      rw [hmap]
      change p (z^d) ∈ openDisk
      rw [← he]
      change perturbIter b n (g w) ∈ openDisk
      rw [hgr hw']
      exact hw
    · rintro ⟨hz,hw⟩
      refine ⟨R.map z,hw,?_⟩
      rw [hmap]
      exact hgl hz
  have hUsub : U ⊆ R.map ⁻¹' openDisk := fun z hz => (hUdesc z).mp hz |>.2
  have hrel : closure U ∩ R.map ⁻¹' openDisk ⊆ U := by
    intro z hz
    let B : Set ℂ := (fun w : ℂ => w^d) ⁻¹' Metric.closedBall (0:ℂ) 2
    have hBc : IsClosed B := (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0:ℂ) 2)).preimage (continuous_id.pow d)
    have hUB : U ⊆ B := fun w hw =>
      Metric.ball_subset_closedBall ((hUdesc w).mp hw).1
    have hzB : z ∈ B := (hBc.closure_subset_iff.mpr hUB) hz.1
    have hzN : ‖z^d‖ ≤ 2 := by simpa [B,Metric.mem_closedBall,dist_zero_right] using hzB
    have hret : ‖R.map z‖ < 1 := by
      simpa [openDisk,Metric.mem_ball,dist_zero_right] using hz.2
    have hl := (perturb_two_sided b n h (z^d) 0 hzN (by simp)).1
    rw [perturb_zero,sub_zero,sub_zero] at hl
    rw [hmap] at hret
    have hs : z^d ∈ sourceDisk := by
      simp only [sourceDisk,Metric.mem_ball,dist_zero_right]
      linarith
    exact (hUdesc z).mpr ⟨hs,hz.2⟩
  have hC0 : (0:ℂ) ∈ R.map ⁻¹' openDisk := hUsub hU0'
  have hC : U = connectedComponentIn (R.map ⁻¹' openDisk) 0 := by
    apply Subset.antisymm (hUc.subset_connectedComponentIn hU0' hUsub)
    exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo'
      ⟨0,mem_connectedComponentIn hC0,hU0'⟩
      (fun z hz => hrel ⟨hz.1,connectedComponentIn_subset _ _ hz.2⟩)
  have hRU : R.source = U := hsource.trans hC.symm
  refine ⟨f,?_,hfbound⟩
  refine ⟨hdepth,ha,hb,hd,hRU.symm ▸ hUo',hRU.symm ▸ hU0',?_,hfan,hf0,?_⟩
  · intro z hz
    exact hUsub (hRU ▸ hz)
  · intro w hw z
    have hw' : w ∈ targetDisk := hsub (Metric.ball_subset_closedBall hw)
    rw [hRU,hfext w hw]
    constructor
    · rintro ⟨hz,he⟩
      have hs := ((hUdesc z).mp hz).1
      rw [hmap] at he
      exact (hgl hs).symm.trans (congrArg g he)
    · intro he
      have hret : R.map z = w := by
        rw [hmap,he]
        exact hgr hw'
      exact ⟨(hUdesc z).mpr ⟨he.symm ▸ hgm hw',hret.symm ▸ hw⟩,hret⟩

/-- Regular actual selected return in its prescribed derivative scale. -/
theorem regular_selected_budget (R : SelectedReturn) (hn : 0 < R.depth)
    (ha : R.sourceScale ≠ 0) (hd : R.degree = 1)
    (hx : ∀ k < R.depth, returnOrbit R.c R.origin k ≠ 0)
    (hscale : R.targetScale = orbitScale R.c R.origin R.sourceScale R.depth)
    (hbudget : budget (orbitCoefficient R.c R.origin R.sourceScale) R.depth ≤ 1/100)
    (hsource : R.source = connectedComponentIn (R.map ⁻¹' openDisk) 0) :
    ∃ f : DiskFunction, R.realizes f ∧ f ∈ diskBounds 2 (1/2) := by
  have hb : R.targetScale ≠ 0 := by
    rw [hscale]
    exact orbitScale_ne_zero _ _ _ ha _ hx
  apply budget_realizes_selected_component R _ _ hbudget hn ha hb (Or.inl hd) _ hsource
  intro z
  unfold SelectedReturn.map
  rw [orbit_normalization_exact _ _ _ _ _ hx,hscale,hd,pow_one]
  field_simp [orbitScale_ne_zero _ _ _ ha _ hx] <;> ring

/-- Initial quadratic step, followed by the actual critical-free tail.
The prescribed source scale is squared exactly once. -/
theorem critical_selected_budget (R : SelectedReturn) (n : ℕ)
    (hn : R.depth = n+1) (ho : R.origin = 0)
    (ha : R.sourceScale ≠ 0) (hd : R.degree = 2)
    (hx : ∀ k < n, returnOrbit R.c R.c k ≠ 0)
    (hscale : R.targetScale = orbitScale R.c R.c (R.sourceScale^2) n)
    (hbudget : budget (orbitCoefficient R.c R.c (R.sourceScale^2)) n ≤ 1/100)
    (hsource : R.source = connectedComponentIn (R.map ⁻¹' openDisk) 0) :
    ∃ f : DiskFunction, R.realizes f ∧ f ∈ diskBounds 2 (1/2) := by
  have hb : R.targetScale ≠ 0 := by
    rw [hscale]
    exact orbitScale_ne_zero _ _ _ (pow_ne_zero 2 ha) _ hx
  apply budget_realizes_selected_component R _ _ hbudget (by omega) ha hb (Or.inr hd) _ hsource
  intro z
  unfold SelectedReturn.map
  rw [ho,zero_add,hn,critical_normalization_exact _ _ _ _ hx,hscale,hd]
  field_simp [orbitScale_ne_zero _ _ _ (pow_ne_zero 2 ha) _ hx] <;> ring

end
end H3BudgetActualSelectedReturn
