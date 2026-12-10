import TelescopeCollarRecognition
import UniformThreeReturnRenormalization

/-!
# Cyclic margins for actual selected quadratic returns

The stage domains are defined as components of the physical polynomial
pullback, not as fields of a supplied telescope record. A closing root
margin allows a decreasing schedule of terminal radii to give strict
compact containment at every stage, including the closing junction.
-/

namespace LoopsCyclicMargins

open Set Function Metric Topology
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsTelescopeRamification LoopsQuadraticCylinderCensus
open LimitingCrestQuadraticReturn ThreeReturnCollar ThreeReturnPhysical
open UniformThreeReturn UniformThreeReturnRenormalization

noncomputable section

/-- The suffix pullback containing the actual critical orbit at time j. -/
def suffixCore (c : ℂ) (n : ℕ) (V : Set ℂ) (j : ℕ) : Set ℂ :=
  connectedComponentIn (orbit c (n-j) ⁻¹' V) (orbit c j 0)

theorem suffix_anchor_image (c : ℂ) {n j : ℕ} (hj : j ≤ n) :
    orbit c (n-j) (orbit c j 0) = orbit c n 0 := by
  rw [← quadratic_orbit_add c j (n-j) 0, Nat.add_sub_of_le hj]

theorem suffix_anchor_mem (c : ℂ) {n j : ℕ} (hj : j ≤ n) {V : Set ℂ}
    (hv : orbit c n 0 ∈ V) : orbit c j 0 ∈ suffixCore c n V j := by
  apply mem_connectedComponentIn
  change orbit c (n-j) (orbit c j 0) ∈ V
  rwa [suffix_anchor_image c hj]

theorem suffix_zero (c : ℂ) (n : ℕ) (V : Set ℂ) :
    suffixCore c n V 0 = connectedComponentIn (orbit c n ⁻¹' V) 0 := by
  simp [suffixCore, orbit]

theorem suffix_terminal (c : ℂ) (n : ℕ) {V : Set ℂ}
    (hc : IsPreconnected V) (hv : orbit c n 0 ∈ V) :
    suffixCore c n V n = V := by
  change connectedComponentIn (orbit c (n-n) ⁻¹' V) (orbit c n 0) = V
  rw [Nat.sub_self]
  change connectedComponentIn (id ⁻¹' V) (orbit c n 0) = V
  rw [preimage_id]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (hc.subset_connectedComponentIn hv Subset.rfl)

theorem suffix_mono (c : ℂ) (n j : ℕ) {V W : Set ℂ} (h : V ⊆ W) :
    suffixCore c n V j ⊆ suffixCore c n W j :=
  connectedComponentIn_mono _ (preimage_mono h)

theorem suffix_open (c : ℂ) (n j : ℕ) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (suffixCore c n V j) :=
  (hV.preimage (quadratic_orbit_continuous c (n-j))).connectedComponentIn

theorem suffix_compact (c : ℂ) {n j : ℕ} (hj : j ≤ n) {K : Set ℂ}
    (hK : IsCompact K) (hv : orbit c n 0 ∈ K) :
    IsCompact (suffixCore c n K j) :=
  proper_component_compact _ (orbit_proper c (n-j)) K hK _
    (by rwa [suffix_anchor_image c hj])

/-- Closing a selected open pullback cannot jump to a different
component of the closed target pullback. -/
theorem suffix_closure_subset (c : ℂ) {n j : ℕ} (hj : j ≤ n)
    {V K : Set ℂ} (hK : IsClosed K) (hVK : V ⊆ K)
    (hv : orbit c n 0 ∈ V) :
    closure (suffixCore c n V j) ⊆ suffixCore c n K j := by
  have hpre : IsPreconnected (suffixCore c n V j) :=
    isPreconnected_connectedComponentIn
  have hcl : closure (suffixCore c n V j) ⊆ orbit c (n-j) ⁻¹' K :=
    (hK.preimage (quadratic_orbit_continuous c (n-j))).closure_subset_iff.mpr
      ((connectedComponentIn_subset _ _).trans (preimage_mono hVK))
  exact hpre.closure.subset_connectedComponentIn
    (subset_closure (suffix_anchor_mem c hj hv)) hcl

/-- The physical prefix carries the selected full return component
onto the actual suffix component. -/
theorem suffix_prefix_image (c : ℂ) {n j : ℕ} (hj : j ≤ n)
    {V : Set ℂ} (ho : IsOpen V) (hv : orbit c n 0 ∈ V) :
    orbit c j '' suffixCore c n V 0 = suffixCore c n V j := by
  have he : orbit c (n-j) ∘ orbit c j = orbit c n := by
    funext z
    change orbit c (n-j) (orbit c j z) = orbit c n z
    rw [← quadratic_orbit_add c j (n-j) z, Nat.add_sub_of_le hj]
  have hcomp := component_pullback_comp (orbit c j) (orbit c (n-j))
    V 0 (quadratic_orbit_continuous c j) (by rwa [suffix_anchor_image c hj])
  have hroot : suffixCore c n V 0 =
      connectedComponentIn (orbit c j ⁻¹' suffixCore c n V j) 0 := by
    rw [suffix_zero]
    simpa only [suffixCore, he] using hcomp.symm
  rw [hroot]
  exact orbit_component_image c j _ (suffix_open c n j ho)
    isPreconnected_connectedComponentIn 0 (suffix_anchor_mem c hj hv)

/-- Exact identification of each stage with a component of the pullback
of the next stage; the anchor and clock are not freely chosen labels. -/
theorem suffix_step (c : ℂ) {n j : ℕ} (hj : j < n)
    {V : Set ℂ} (hv : orbit c n 0 ∈ V) :
    suffixCore c n V j =
      connectedComponentIn (orbit c 1 ⁻¹' suffixCore c n V (j+1)) (orbit c j 0) := by
  have he : orbit c (n-(j+1)) ∘ orbit c 1 = orbit c (n-j) := by
    funext z
    change orbit c (n-(j+1)) (orbit c 1 z) = orbit c (n-j) z
    rw [← quadratic_orbit_add c 1 (n-(j+1)) z,
      show 1 + (n-(j+1)) = n-j by omega]
  have ha : orbit c 1 (orbit c j 0) = orbit c (j+1) 0 :=
    (quadratic_orbit_add c j 1 0).symm
  have hcomp := component_pullback_comp (orbit c 1) (orbit c (n-(j+1)))
    V (orbit c j 0) (quadratic_orbit_continuous c 1) (by
      rwa [ha, suffix_anchor_image c (Nat.succ_le_of_lt hj)])
  simpa only [suffixCore, he, ha] using hcomp.symm

/-- Only the initial quadratic step can identify points in a return
with the exact signed collision law. The later suffix maps are injective,
including on the entire selected open component. -/
theorem suffix_injective_of_signed (c : ℂ) {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n)
    {V : Set ℂ} (ho : IsOpen V) (hv : orbit c n 0 ∈ V)
    (hsign : ∀ z ∈ suffixCore c n V 0, ∀ w ∈ suffixCore c n V 0,
      orbit c n z = orbit c n w → z = w ∨ z = -w) :
    InjOn (orbit c (n-j)) (suffixCore c n V j) := by
  intro x hx y hy hxy
  rw [← suffix_prefix_image c hjn ho hv] at hx hy
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  rw [← quadratic_orbit_add c j (n-j) z, ← quadratic_orbit_add c j (n-j) w,
    Nat.add_sub_of_le hjn] at hxy
  rcases hsign z hz w hw hxy with he | he
  · rw [he]
  · rw [he]
    have h1 : orbit c 1 (-w) = orbit c 1 w := by
      change (-w)^2+c = w^2+c
      ring
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [show k.succ = 1+k by omega, quadratic_orbit_add c 1 k (-w),
      quadratic_orbit_add c 1 k w, h1]

/-- A property of the single actual root return, not a cyclic stage
system. No Jordan collars, lifted maps, or intermediate route are input. -/
def ClosingReturn (c : ℂ) (n : ℕ) (r R : ℝ) : Prop :=
  0 < n ∧ 0 < r ∧ r < R ∧
    orbit c n 0 ∈ ball 0 r ∧
    closure (suffixCore c n (ball 0 R) 0) ⊆ ball 0 r ∧
    (∀ z ∈ suffixCore c n (ball 0 R) 0, ∀ w ∈ suffixCore c n (ball 0 R) 0,
      orbit c n z = orbit c n w → z = w ∨ z = -w)

def cyclicRadius (n : ℕ) (r δ : ℝ) (j : ℕ) : ℝ :=
  r + δ * ((n-j : ℕ) : ℝ)

theorem cyclic_radius_lower (n j : ℕ) {r δ : ℝ} (hδ : 0 ≤ δ) :
    r ≤ cyclicRadius n r δ j := by
  unfold cyclicRadius
  exact le_add_of_nonneg_right (mul_nonneg hδ (Nat.cast_nonneg _))

theorem cyclic_radius_upper (n j : ℕ) {r δ : ℝ} (hδ : 0 ≤ δ) :
    cyclicRadius n r δ j ≤ r+δ*(n : ℝ) := by
  unfold cyclicRadius
  have hn : ((n-j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
  gcongr

theorem cyclic_radius_strict {n j : ℕ} (hj : j < n) {r δ : ℝ} (hδ : 0 < δ) :
    cyclicRadius n r δ (j+1) < cyclicRadius n r δ j := by
  unfold cyclicRadius
  have hn : ((n-(j+1) : ℕ) : ℝ) < ((n-j : ℕ) : ℝ) := by
    exact_mod_cast (show n-(j+1) < n-j by omega)
  linarith only [mul_lt_mul_of_pos_left hn hδ]

/-- Target disks: the initial disk is the closing root target; all
later targets are actual suffix components. -/
def cyclicB (c : ℂ) (n : ℕ) (r δ : ℝ) (j : ℕ) : Set ℂ :=
  if j = 0 then ball 0 r else suffixCore c n (ball 0 (cyclicRadius n r δ j)) j

/-- Source disks: pull back the next target's radius along the entire
remaining physical suffix, selecting the actual critical-orbit anchor. -/
def cyclicA (c : ℂ) (n : ℕ) (r δ : ℝ) (j : ℕ) : Set ℂ :=
  suffixCore c n (ball 0 (cyclicRadius n r δ (j+1))) j

theorem cyclicB_terminal (c : ℂ) {n : ℕ} (hn : 0 < n) {r δ : ℝ}
    (hv : orbit c n 0 ∈ ball 0 r) :
    cyclicB c n r δ n = cyclicB c n r δ 0 := by
  simp only [cyclicB, if_pos rfl, if_neg hn.ne']
  simp only [cyclicRadius, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  exact suffix_terminal c n (convex_ball _ _).isPreconnected hv

/-- One explicit radius schedule supplies compact margins and exact
stage pullbacks for the complete cyclic route. The closing inequality
uses the root margin, not an interior condition on a Julia carrier. -/
theorem cyclic_planar_margins (c : ℂ) {n : ℕ} {r R δ : ℝ}
    (h : ClosingReturn c n r R) (hδ : 0 < δ)
    (hbudget : r + δ*(n : ℝ) < R) :
    cyclicB c n r δ n = cyclicB c n r δ 0 ∧
    (∀ j ≤ n, IsOpen (cyclicB c n r δ j) ∧ IsPreconnected (cyclicB c n r δ j)) ∧
    ∀ j < n,
      orbit c j 0 ∈ cyclicA c n r δ j ∧
      IsOpen (cyclicA c n r δ j) ∧
      IsPreconnected (cyclicA c n r δ j) ∧
      IsCompact (closure (cyclicA c n r δ j)) ∧
      closure (cyclicA c n r δ j) ⊆ cyclicB c n r δ j ∧
      cyclicA c n r δ j =
        connectedComponentIn (orbit c 1 ⁻¹' cyclicB c n r δ (j+1)) (orbit c j 0) ∧
      orbit c 1 '' cyclicA c n r δ j = cyclicB c n r δ (j+1) := by
  rcases h with ⟨hn,hr,hR,hv,hclose,hsign⟩
  have hv' (j : ℕ) : orbit c n 0 ∈ ball 0 (cyclicRadius n r δ j) :=
    ball_subset_ball (cyclic_radius_lower n j hδ.le) hv
  have hB (j : ℕ) : IsOpen (cyclicB c n r δ j) ∧ IsPreconnected (cyclicB c n r δ j) := by
    by_cases hj : j = 0
    · simp only [cyclicB, if_pos hj]
      exact ⟨isOpen_ball, (convex_ball _ _).isPreconnected⟩
    · simp only [cyclicB, if_neg hj]
      exact ⟨suffix_open c n j isOpen_ball, isPreconnected_connectedComponentIn⟩
  refine ⟨cyclicB_terminal c hn hv, fun j _ => hB j, ?_⟩
  intro j hj
  have hmem : orbit c j 0 ∈ cyclicA c n r δ j := suffix_anchor_mem c hj.le (hv' (j+1))
  have hcl : closure (cyclicA c n r δ j) ⊆
      suffixCore c n (closedBall 0 (cyclicRadius n r δ (j+1))) j :=
    suffix_closure_subset c hj.le isClosed_closedBall ball_subset_closedBall (hv' (j+1))
  have hcomp : IsCompact (suffixCore c n (closedBall 0 (cyclicRadius n r δ (j+1))) j) :=
    suffix_compact c hj.le (isCompact_closedBall _ _) (ball_subset_closedBall (hv' (j+1)))
  have hcontain : closure (cyclicA c n r δ j) ⊆ cyclicB c n r δ j := by
    by_cases hj0 : j=0
    · subst j
      simp only [cyclicB, if_pos rfl]
      have hsub : ball (0 : ℂ) (cyclicRadius n r δ (0+1)) ⊆ ball 0 R :=
        ball_subset_ball ((cyclic_radius_upper n (0+1) hδ.le).trans hbudget.le)
      exact (closure_mono (suffix_mono c n 0 hsub)).trans hclose
    · simp only [cyclicB, if_neg hj0]
      exact hcl.trans (suffix_mono c n j (closedBall_subset_ball (cyclic_radius_strict hj hδ)))
  have hstage : cyclicA c n r δ j =
      connectedComponentIn (orbit c 1 ⁻¹' cyclicB c n r δ (j+1)) (orbit c j 0) := by
    simp only [cyclicB, if_neg (Nat.succ_ne_zero j)]
    exact suffix_step c hj (hv' (j+1))
  have hforward : orbit c 1 (orbit c j 0) ∈ cyclicB c n r δ (j+1) := by
    rw [← quadratic_orbit_add c j 1 0]
    simp only [cyclicB, if_neg (Nat.succ_ne_zero j)]
    exact suffix_anchor_mem c (by omega) (hv' (j+1))
  refine ⟨hmem, suffix_open c n j isOpen_ball, isPreconnected_connectedComponentIn,
    hcomp.of_isClosed_subset isClosed_closure hcl, hcontain, hstage, ?_⟩
  rw [hstage]
  exact orbit_component_image c 1 _ (hB (j+1)).1 (hB (j+1)).2 _ hforward

/-- An actual root class, witnessed by the merged quantitative
three-return family. The result is about the physical polynomial,
not a choice of abstract carrier or an arbitrary cycle record. -/
theorem closing_return_of_uniform (p : ℕ) (hp : 3 ≤ p) (c : ℝ)
    (hc : PhysicalRenormalization c p) :
    ClosingReturn (c : ℂ) (3*p)
      (3 * LimitingCrestQuadraticReturn.criticalValue c p / 20)
      (LimitingCrestQuadraticReturn.criticalValue c p / 6) := by
  let d := criticalValue c p
  have hcanon := hc.collar.toCanonicalCollar
  have hd : 0 < d := hcanon.scale_pos
  have he : orbit (c : ℂ) (3*p) = (quadraticMap c)^[3*p] := by
    rw [orbit_map_eq_iterate]
    rfl
  have hroot : suffixCore (c : ℂ) (3*p) (ball 0 (d/6)) 0 = physicalSource c p := by
    rw [suffix_zero, he, physicalSource_eq_component c p hd (collar_critical_value hcanon)]
    rfl
  have hcrit : orbit (c : ℂ) (3*p) 0 ∈ physicalSource c p := by
    rw [he]
    simpa only [Nat.mul_one] using hc.critical_orbit_in_source 1
  refine ⟨by omega, by positivity, by linarith, ?_, ?_, ?_⟩
  · exact hcanon.physical_closure_inside (subset_closure hcrit)
  · rw [hroot]
    exact hcanon.physical_closure_inside
  · intro z hz w hw hzw
    rw [hroot] at hz hw
    rw [he] at hzw
    have hcollision : ∀ {u v : ℂ}, u ∈ ThreeReturnDomain.source c p →
        v ∈ ThreeReturnDomain.source c p →
        (ThreeReturnDomain.threeReturn c p u = ThreeReturnDomain.threeReturn c p v ↔
          u = v ∨ u = -v) := by
      intro u v hu hv
      apply selected_collision_iff hp hc.collar.selected
      · have h := mem_ball_zero_iff.mp (hcanon.closure_inside (subset_closure hu))
        linarith
      · have h := mem_ball_zero_iff.mp (hcanon.closure_inside (subset_closure hv))
        linarith
    exact (physical_collision_iff c p hd hcollision hz hw).mp hzw

theorem actual_closing_return_exists (p : ℕ) (hp : 3 ≤ p) :
    ∃ c : ℝ, ClosingReturn (c : ℂ) (3*p)
      (3 * LimitingCrestQuadraticReturn.criticalValue c p / 20)
      (LimitingCrestQuadraticReturn.criticalValue c p / 6) := by
  obtain ⟨c,hc⟩ := exists_uniform_three_return p hp
  exact ⟨c, closing_return_of_uniform p hp c hc⟩

end
end LoopsCyclicMargins
