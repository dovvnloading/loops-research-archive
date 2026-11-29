import H3BudgetActualSelectedReturn
import H3ElementaryReturnAdmissibility

/-!
# Positive-coefficient actual regular returns: a depth-independent budget

No lower bound on the distance of the orbit from the critical point.
The budget is derived from the real inverse of the actual selected
univalent component, not assumed as an additional analytic bound.
The positive coefficient class is an explicit restriction of scope.
-/

namespace H3PositiveReturnBudget

open Set Function Filter
open scoped Topology
open H3NormalizedOrbitBudget H3BudgetInverseDisk H3BudgetActualSelectedReturn
open H3NormalizedReturnAtlas H3NormalizedReturnReconstruction
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus

noncomputable section

def step (b z : ℂ) : ℂ := z+b*z^2

theorem step_open_proper (b : ℂ) : IsOpenMap (step b) ∧ IsProperMap (step b) := by
  by_cases hb : b = 0
  · subst b
    rw [show step 0 = id by funext z; simp [step]]
    exact ⟨IsOpenMap.id,isProperMap_id⟩
  · let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (1/(2*b))
    let h : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ b hb
    let k : ℂ ≃ₜ ℂ := Homeomorph.addRight (-(1/(4*b)))
    have he : step b = k ∘ h ∘ (fun z : ℂ => z^2) ∘ e := by
      funext z
      change z+b*z^2 = b*(z+1/(2*b))^2-(1/(4*b))
      field_simp [hb] <;> ring
    have ho : IsOpenMap (fun z : ℂ => z^2) := by
      simpa only [add_zero] using quadratic_open 0
    have hp : IsProperMap (fun z : ℂ => z^2) := by
      simpa only [add_zero] using quadratic_proper 0
    rw [he]
    exact ⟨k.isOpenMap.comp (h.isOpenMap.comp (ho.comp e.isOpenMap)),
      k.isProperMap.comp (h.isProperMap.comp (hp.comp e.isProperMap))⟩

theorem perturb_open_proper (b : ℕ → ℂ) (n : ℕ) :
    IsOpenMap (perturbIter b n) ∧ IsProperMap (perturbIter b n) := by
  induction n with
  | zero => exact ⟨IsOpenMap.id,isProperMap_id⟩
  | succ n ih =>
    change IsOpenMap (step (b n) ∘ perturbIter b n) ∧
      IsProperMap (step (b n) ∘ perturbIter b n)
    exact ⟨(step_open_proper _).1.comp ih.1,(step_open_proper _).2.comp ih.2⟩

def selectedComponent (b : ℕ → ℂ) (n : ℕ) : Set ℂ :=
  connectedComponentIn (perturbIter b n ⁻¹' openDisk) 0

theorem selectedComponent_onto (b : ℕ → ℂ) (n : ℕ) :
    perturbIter b n '' selectedComponent b n = openDisk := by
  let p := perturbIter b n
  let S := p ⁻¹' openDisk
  have hS : IsOpen S := Metric.isOpen_ball.preimage (perturb_open_proper b n).2.continuous
  have h0 : (0:ℂ) ∈ S := by
    change perturbIter b n 0 ∈ openDisk
    rw [perturb_zero]
    simp [openDisk]
  exact localized_component_image p S openDisk (perturb_open_proper b n).1
    (perturb_open_proper b n).2.isClosedMap hS
    (convex_ball (0:ℂ) 1).isPreconnected (fun _ hz => hz) (fun _ hz => hz.2) 0 h0

theorem perturb_conj (b : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    perturbIter (fun i => (b i : ℂ)) n (star z) =
      star (perturbIter (fun i => (b i : ℂ)) n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [perturbIter,perturbIter,ih,star_add,star_mul,star_pow]
    have he : star ((b n:ℝ):ℂ) = (b n:ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def]
    rw [he]
    ring

/-- The actual selected inverse of a real target is real, as its
component through zero is invariant under conjugation. -/
theorem real_inverse_exists (b : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1)
    (hi : InjOn (perturbIter (fun i => (b i : ℂ)) n)
      (selectedComponent (fun i => (b i : ℂ)) n)) :
    ∃ x : ℝ, (x:ℂ) ∈ selectedComponent (fun i => (b i : ℂ)) n ∧
      perturbIter (fun i => (b i : ℂ)) n (x:ℂ) = -(r:ℂ) := by
  let p := perturbIter (fun i => (b i : ℂ)) n
  let S := p ⁻¹' openDisk
  let U := selectedComponent (fun i => (b i : ℂ)) n
  have h0S : (0:ℂ) ∈ S := by
    change perturbIter _ n 0 ∈ openDisk
    rw [perturb_zero]
    simp [openDisk]
  have h0U : (0:ℂ) ∈ U := mem_connectedComponentIn h0S
  have hSconj : MapsTo (star : ℂ → ℂ) S S := by
    intro z hz
    change p z ∈ openDisk at hz
    change p (star z) ∈ openDisk
    rw [show p (star z) = star (p z) from perturb_conj b n z]
    simpa [openDisk,Metric.mem_ball,dist_zero_right] using hz
  have hUconj : (star : ℂ → ℂ) '' U ⊆ U := by
    have hc : IsPreconnected ((star : ℂ → ℂ) '' U) :=
      isPreconnected_connectedComponentIn.image _ continuous_star.continuousOn
    have hz : (0:ℂ) ∈ (star : ℂ → ℂ) '' U := ⟨0,h0U,by simp⟩
    have hs : (star : ℂ → ℂ) '' U ⊆ S := by
      rintro _ ⟨z,hz,rfl⟩
      exact hSconj (connectedComponentIn_subset _ _ hz)
    exact hc.subset_connectedComponentIn hz hs
  have ht : -(r:ℂ) ∈ openDisk := by
    simpa [openDisk,Metric.mem_ball,dist_zero_right,abs_of_pos hr] using hr1
  obtain ⟨z,hz,hret⟩ : -(r:ℂ) ∈ p '' U :=
    (selectedComponent_onto (fun i => (b i : ℂ)) n).symm ▸ ht
  have hzstar : star z ∈ U := hUconj ⟨z,hz,rfl⟩
  have he : p (star z) = p z := by
    rw [show p (star z) = star (p z) from perturb_conj b n z,hret]
    simp
  have hfix : star z = z := hi hzstar hz he
  have him : z.im = 0 := by
    have h := congrArg Complex.im hfix
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  have hreal : (z.re:ℂ) = z := by
    apply Complex.ext <;> simp [him]
  exact ⟨z.re,by rwa [hreal],by rwa [hreal]⟩

def realPerturb (b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0,x => x
  | n+1,x => realPerturb b n x+b n*(realPerturb b n x)^2

theorem perturb_ofReal (b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    perturbIter (fun i => (b i : ℂ)) n (x:ℂ) = (realPerturb b n x:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [perturbIter,realPerturb,ih,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]

theorem realPerturb_nonneg_forward (b : ℕ → ℝ) (n k : ℕ) (x : ℝ)
    (hkn : k ≤ n) (hb : ∀ i < n, 0 ≤ b i)
    (hx : 0 ≤ realPerturb b k x) : 0 ≤ realPerturb b n x := by
  induction n with
  | zero =>
    have he : k=0 := by omega
    subst k
    exact hx
  | succ n ih =>
    by_cases he : k=n+1
    · simpa [he] using hx
    · have hprev := ih (by omega) (fun i hi => hb i (by omega))
      change 0 ≤ realPerturb b n x+b n*(realPerturb b n x)^2
      exact add_nonneg hprev (mul_nonneg (hb n (by omega)) (sq_nonneg _))

/-- Reciprocal inequality along one actual negative real inverse
history. Positivity is what makes the absolute coefficient sum
controlled, with no bound on the number of stages. -/
theorem budget_of_negative_endpoint (b : ℕ → ℝ) (n : ℕ) (x r : ℝ)
    (hr : 0 < r) (hb : ∀ i < n, 0 ≤ b i)
    (he : realPerturb b n x = -r) :
    budget (fun i => (b i : ℂ)) n ≤ 1/r := by
  have ht (k : ℕ) (hk : k ≤ n) : 0 < -realPerturb b k x := by
    by_contra! hh
    have h := realPerturb_nonneg_forward b n k x hk hb (by linarith)
    rw [he] at h
    linarith
  have hsum (k : ℕ) (hk : k ≤ n) :
      budget (fun i => (b i : ℂ)) k+1/(-x) ≤ 1/(-realPerturb b k x) := by
    induction k with
    | zero => simp [budget,realPerturb]
    | succ k ih =>
      have hk' : k ≤ n := by omega
      have hklt : k < n := by omega
      let t := -realPerturb b k x
      let u := -realPerturb b (k+1) x
      have htpos : 0 < t := ht k hk'
      have hupos : 0 < u := ht (k+1) hk
      have hrec : u = t-b k*t^2 := by
        dsimp [t,u]
        rw [realPerturb]
        ring
      have heq : (1/t+b k)*u = 1-(b k*t)^2 := by
        rw [hrec]
        field_simp [htpos.ne'] <;> ring
      have hineq : 1/t+b k ≤ 1/u :=
        (le_div_iff₀ hupos).mpr (by rw [heq]; nlinarith [sq_nonneg (b k*t)])
      have hp := ih hk'
      change budget (fun i => (b i : ℂ)) k+1/(-x) ≤ 1/t at hp
      change budget (fun i => (b i : ℂ)) k+‖(b k:ℂ)‖+1/(-x) ≤ 1/u
      rw [Complex.norm_real,Real.norm_of_nonneg (hb k hklt)]
      linarith
  have h := hsum n (le_refl _)
  rw [he,neg_neg] at h
  have hxpos : 0 < -x := ht 0 (Nat.zero_le n)
  linarith [div_nonneg zero_le_one hxpos.le]

theorem positive_selected_budget_for_radius (b : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i < n, 0 ≤ b i)
    (hi : InjOn (perturbIter (fun i => (b i:ℂ)) n)
      (selectedComponent (fun i => (b i:ℂ)) n))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    budget (fun i => (b i:ℂ)) n ≤ 1/r := by
  obtain ⟨x,_,hx⟩ := real_inverse_exists b n r hr hr1 hi
  rw [perturb_ofReal,← Complex.ofReal_neg] at hx
  exact budget_of_negative_endpoint b n x r hr hb (Complex.ofReal_injective hx)

/-- Bound from the whole actual unit target, not from a separation
condition or a preassigned small distortion budget. -/
theorem positive_selected_budget (b : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i < n, 0 ≤ b i)
    (hi : InjOn (perturbIter (fun i => (b i:ℂ)) n)
      (selectedComponent (fun i => (b i:ℂ)) n)) :
    budget (fun i => (b i:ℂ)) n ≤ 1 := by
  by_contra! h
  let B := budget (fun i => (b i:ℂ)) n
  have hB : 1 < B := h
  let r : ℝ := (1+B⁻¹)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hri : B⁻¹ < 1 := by
    simpa [one_div] using (div_lt_one₀ (by linarith : 0 < B)).mpr hB
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hbound : B ≤ 1/r := positive_selected_budget_for_radius b n hb hi r hr hr1
  have hh := (le_div_iff₀ hr).mp hbound
  have he : B*r = (B+1)/2 := by
    dsimp [r]
    field_simp [show B ≠ 0 by linarith] <;> ring
  linarith

theorem perturb_prefix_congr (b d : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n, b i=d i) : perturbIter b n=perturbIter d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    simp only [perturbIter,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem budget_prefix_congr (b d : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n, b i=d i) : budget b n=budget d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [budget,ih (fun i hi => h i (by omega)),h n (by omega)]

/-- The positive-coefficient class of actual prescribed physical
regular returns. The branch is the entire actual normalized component.
The real sign condition is explicit; no calibrated H3 implication
to that sign condition is asserted. -/
def PositiveRegularReturn (R : SelectedReturn) : Prop :=
  R.sourceScale ≠ 0 ∧
  (∀ i < R.depth, returnOrbit R.c R.origin i ≠ 0) ∧
  R.targetScale = orbitScale R.c R.origin R.sourceScale R.depth ∧
  R.source = connectedComponentIn (R.map ⁻¹' openDisk) 0 ∧
  InjOn R.map R.source ∧
  ∀ i < R.depth, (orbitCoefficient R.c R.origin R.sourceScale i).im=0 ∧
    0 ≤ (orbitCoefficient R.c R.origin R.sourceScale i).re

theorem actual_positive_regular_budget (R : SelectedReturn) (h : PositiveRegularReturn R) :
    budget (orbitCoefficient R.c R.origin R.sourceScale) R.depth ≤ 1 := by
  rcases h with ⟨ha,hx,hscale,hsource,hi,hpos⟩
  let b : ℕ → ℂ := orbitCoefficient R.c R.origin R.sourceScale
  let d : ℕ → ℝ := fun i => (b i).re
  have hcoeff (i : ℕ) (hi : i < R.depth) : b i = (d i:ℂ) := by
    apply Complex.ext
    · simp [d]
    · simpa [d] using (hpos i hi).1
  have hmap : R.map = perturbIter b R.depth := by
    funext z
    unfold SelectedReturn.map
    rw [orbit_normalization_exact _ _ _ _ _ hx,hscale]
    field_simp [orbitScale_ne_zero _ _ _ ha _ hx]
    <;> ring
  have hp := perturb_prefix_congr b (fun i => (d i:ℂ)) R.depth hcoeff
  have hD : R.map = perturbIter (fun i => (d i:ℂ)) R.depth := hmap.trans hp
  rw [hD] at hsource hi
  rw [hsource] at hi
  have hB := positive_selected_budget d R.depth (fun i hi => (hpos i hi).2) hi
  rw [← budget_prefix_congr b (fun i => (d i:ℂ)) R.depth hcoeff] at hB
  exact hB

/-- Covariance under a fixed restriction of the normalized disk. -/
theorem budget_scale (b : ℕ → ℂ) (q : ℂ) (n : ℕ) :
    budget (fun i => q*b i) n = ‖q‖*budget b n := by
  induction n with
  | zero => simp [budget]
  | succ n ih => rw [budget,budget,ih,norm_mul,mul_add]

theorem perturb_scale (b : ℕ → ℂ) (q z : ℂ) (n : ℕ) :
    perturbIter b n (q*z) = q*perturbIter (fun i => q*b i) n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [perturbIter,ih]
    ring

/-- The small budget on a fixed subdisk is a conclusion. The inverse
is in the original prescribed coordinates and lands in the original
connected preimage component. -/
theorem bounded_budget_actual_subdisk (b : ℕ → ℂ) (n : ℕ)
    (hb : budget b n ≤ 1) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) (3/200)) ∧ g 0=0 ∧
      MapsTo g (Metric.ball (0:ℂ) (3/200)) (selectedComponent b n) ∧
      RightInvOn g (perturbIter b n) (Metric.ball (0:ℂ) (3/200)) ∧
      ∀ u v : ℂ, ‖u‖ ≤ 1/100 → ‖v‖ ≤ 1/100 →
        (1/2)*‖u-v‖ ≤ ‖g u-g v‖ ∧ ‖g u-g v‖ ≤ 2*‖u-v‖ := by
  let q : ℂ := (1/100:ℝ)
  have hqn : ‖q‖=1/100 := by norm_num [q,Complex.norm_real]
  have hq : q≠0 := by norm_num [q]
  let d : ℕ → ℂ := fun i => q*b i
  have hd : budget d n≤1/100 := by
    change budget (fun i => q*b i) n≤1/100
    rw [budget_scale,hqn]
    linarith
  obtain ⟨h,hha,hh0,_,hhr,_,hhl⟩ := budget_inverse_disk d n hd
  let G : ℂ → ℂ := fun w => q*h (w/q)
  let D := Metric.ball (0:ℂ) (3/200)
  have hdiv (w : ℂ) (hw : w∈D) : w/q∈targetDisk := by
    have hw' : ‖w‖<3/200 := by simpa [D,Metric.mem_ball,dist_zero_right] using hw
    rw [targetDisk,Metric.mem_ball,dist_zero_right,norm_div,hqn]
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<1/100)).mpr
    linarith
  have hGa : AnalyticOnNhd ℂ G D := by
    intro w hw
    have ha : AnalyticAt ℂ (fun z : ℂ => z/q) w := analyticAt_id.div_const
    have hc := AnalyticAt.comp (g := h) (f := fun z : ℂ => z/q) (hha _ (hdiv w hw)) ha
    exact analyticAt_const.mul hc
  have hG0 : G 0=0 := by simp [G,hh0]
  have hret : RightInvOn G (perturbIter b n) D := by
    intro w hw
    change perturbIter b n (q*h (w/q))=w
    rw [perturb_scale]
    change q*perturbIter d n (h (w/q))=w
    rw [hhr (hdiv w hw)]
    field_simp [hq]
  have hGc : IsPreconnected (G '' D) :=
    (convex_ball (0:ℂ) (3/200)).isPreconnected.image _
      (fun w hw => (hGa w hw).continuousAt.continuousWithinAt)
  have h0 : (0:ℂ)∈G '' D := ⟨0,by simp [D],hG0⟩
  have hsub : G '' D ⊆ perturbIter b n ⁻¹' openDisk := by
    rintro _ ⟨w,hw,rfl⟩
    change perturbIter b n (G w)∈openDisk
    rw [hret hw]
    exact Metric.ball_subset_ball (by norm_num : (3/200:ℝ)≤1) hw
  have hGm : MapsTo G D (selectedComponent b n) := by
    intro w hw
    exact hGc.subset_connectedComponentIn h0 hsub ⟨w,hw,rfl⟩
  refine ⟨G,hGa,hG0,hGm,hret,?_⟩
  intro u v hu hv
  have hunit (w : ℂ) (hw : ‖w‖≤1/100) : w/q∈unitClosed := by
    rw [unitClosed,Metric.mem_closedBall,dist_zero_right,norm_div,hqn]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1/100)).mpr
    simpa using hw
  have hh := hhl (u/q) (hunit u hu) (v/q) (hunit v hv)
  have hdist : ‖u/q-v/q‖=‖u-v‖/(1/100) := by
    rw [← sub_div,norm_div,hqn]
  have hGdist : ‖G u-G v‖=(1/100)*‖h (u/q)-h (v/q)‖ := by
    dsimp [G]
    rw [← mul_sub,norm_mul,hqn]
  rw [hdist] at hh
  rw [hGdist]
  constructor <;> linarith [hh.1,hh.2]

/-- Uniform nondegenerate local inverse for the actual selected
regular return on a fixed subdisk in its given normalization. -/
theorem actual_positive_regular_subdisk (R : SelectedReturn)
    (h : PositiveRegularReturn R) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0:ℂ) (3/200)) ∧ g 0=0 ∧
      MapsTo g (Metric.ball (0:ℂ) (3/200)) R.source ∧
      RightInvOn g R.map (Metric.ball (0:ℂ) (3/200)) ∧
      ∀ u v : ℂ, ‖u‖ ≤ 1/100 → ‖v‖ ≤ 1/100 →
        (1/2)*‖u-v‖ ≤ ‖g u-g v‖ ∧ ‖g u-g v‖ ≤ 2*‖u-v‖ := by
  have hb := actual_positive_regular_budget R h
  rcases h with ⟨ha,hx,hscale,hsource,_,_⟩
  let b := orbitCoefficient R.c R.origin R.sourceScale
  have he : R.map=perturbIter b R.depth := by
    funext z
    unfold SelectedReturn.map
    rw [orbit_normalization_exact _ _ _ _ _ hx,hscale]
    field_simp [orbitScale_ne_zero _ _ _ ha _ hx] <;> ring
  rw [he] at hsource
  rw [he,hsource]
  exact bounded_budget_actual_subdisk b R.depth hb

/-- Exact transport of the selected component under a nonzero complex
dilation. No change of connected branch is allowed. -/
theorem selected_component_scale (b : ℕ → ℂ) (n : ℕ) (q : ℂ) (hq : q ≠ 0) :
    (fun z : ℂ => q*z) '' selectedComponent (fun i => q*b i) n =
      connectedComponentIn
        (perturbIter b n ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0 := by
  let d : ℕ → ℂ := fun i => q*b i
  let U := selectedComponent d n
  let V := connectedComponentIn (perturbIter b n ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hu0 : (0:ℂ) ∈ U := by
    apply mem_connectedComponentIn
    change perturbIter d n 0 ∈ openDisk
    rw [perturb_zero]
    simp [openDisk]
  have hv0 : (0:ℂ) ∈ V := by
    apply mem_connectedComponentIn
    change perturbIter b n 0 ∈ Metric.ball (0:ℂ) ‖q‖
    rw [perturb_zero]
    exact Metric.mem_ball_self hqn
  have hmul : (fun z : ℂ => q*z) '' U ⊆ V := by
    have hc : IsPreconnected ((fun z : ℂ => q*z) '' U) :=
      isPreconnected_connectedComponentIn.image _ (continuous_const.mul continuous_id).continuousOn
    apply hc.subset_connectedComponentIn
    · exact ⟨0,hu0,by simp⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hz' : ‖perturbIter d n z‖ < 1 := by
        have h := connectedComponentIn_subset _ _ hz
        change perturbIter d n z ∈ openDisk at h
        simpa only [openDisk,Metric.mem_ball,dist_zero_right] using h
      change perturbIter b n (q*z) ∈ Metric.ball (0:ℂ) ‖q‖
      rw [Metric.mem_ball,dist_zero_right,perturb_scale,norm_mul]
      exact (mul_lt_mul_of_pos_left hz' hqn).trans_eq (mul_one _)
  have hdiv : (fun z : ℂ => z/q) '' V ⊆ U := by
    have hc : IsPreconnected ((fun z : ℂ => z/q) '' V) :=
      isPreconnected_connectedComponentIn.image _ (continuous_id.div_const q).continuousOn
    apply hc.subset_connectedComponentIn
    · exact ⟨0,hv0,by simp⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hz' : ‖perturbIter b n z‖ < ‖q‖ := by
        have h := connectedComponentIn_subset _ _ hz
        change perturbIter b n z ∈ Metric.ball (0:ℂ) ‖q‖ at h
        simpa only [Metric.mem_ball,dist_zero_right] using h
      have he : perturbIter b n z = q*perturbIter d n (z/q) := by
        have h := perturb_scale b q (z/q) n
        rw [show q*(z/q)=z by field_simp [hq] <;> ring] at h
        exact h
      rw [he,norm_mul] at hz'
      change perturbIter d n (z/q) ∈ openDisk
      rw [openDisk,Metric.mem_ball,dist_zero_right]
      by_contra! h
      have hle := mul_le_mul_of_nonneg_left h hqn.le
      rw [mul_one] at hle
      exact (not_lt_of_ge hle) hz'
  apply Subset.antisymm hmul
  intro z hz
  exact ⟨z/q,hdiv ⟨z,hz,rfl⟩,by field_simp [hq] <;> ring⟩

/-- The real reciprocal telescope extends to any common complex ray.
An enlarged concentric target improves the original coefficient budget
by exactly the dilation factor. -/
theorem scaled_ray_selected_budget (b : ℕ → ℂ) (n : ℕ) (q : ℂ)
    (hq : q ≠ 0) (hphase : ∀ i < n, (q*b i).im = 0 ∧ 0 ≤ (q*b i).re)
    (hi : InjOn (perturbIter b n)
      (connectedComponentIn (perturbIter b n ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0)) :
    ‖q‖*budget b n ≤ 1 := by
  let d : ℕ → ℂ := fun i => q*b i
  let a : ℕ → ℝ := fun i => (d i).re
  have he (i : ℕ) (hi' : i < n) : d i = (a i:ℂ) := by
    apply Complex.ext
    · simp [a]
    · simpa [d,a] using (hphase i hi').1
  have hmap : perturbIter d n = perturbIter (fun i => (a i:ℂ)) n :=
    perturb_prefix_congr _ _ _ he
  have hinj : InjOn (perturbIter d n) (selectedComponent d n) := by
    intro x hx y hy hxy
    have hC := selected_component_scale b n q hq
    have hx' : q*x ∈ connectedComponentIn
        (perturbIter b n ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0 :=
      hC ▸ (show q*x ∈ (fun z : ℂ => q*z) '' selectedComponent d n from ⟨x,hx,rfl⟩)
    have hy' : q*y ∈ connectedComponentIn
        (perturbIter b n ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0 :=
      hC ▸ (show q*y ∈ (fun z : ℂ => q*z) '' selectedComponent d n from ⟨y,hy,rfl⟩)
    have h := hi hx' hy' (by rw [perturb_scale,perturb_scale]; exact congrArg (fun z : ℂ => q*z) hxy)
    exact mul_left_cancel₀ hq h
  have hinj' : InjOn (perturbIter (fun i => (a i:ℂ)) n)
      (selectedComponent (fun i => (a i:ℂ)) n) := by
    simpa only [selectedComponent,hmap] using hinj
  have hb := positive_selected_budget a n (fun i hi' => (hphase i hi').2) hinj'
  rw [← budget_prefix_congr d (fun i => (a i:ℂ)) n he] at hb
  simpa only [d,budget_scale] using hb

/-- Apply the scaled-ray telescope to the exact quadratic iterate in
its original derivative normalization. -/
theorem actual_scaled_ray_budget (R : SelectedReturn) (q : ℂ)
    (hq : q ≠ 0) (ha : R.sourceScale ≠ 0)
    (hx : ∀ i < R.depth, returnOrbit R.c R.origin i ≠ 0)
    (hscale : R.targetScale = orbitScale R.c R.origin R.sourceScale R.depth)
    (hphase : ∀ i < R.depth,
      (q*orbitCoefficient R.c R.origin R.sourceScale i).im = 0 ∧
      0 ≤ (q*orbitCoefficient R.c R.origin R.sourceScale i).re)
    (hi : InjOn R.map (connectedComponentIn
      (R.map ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0)) :
    ‖q‖*budget (orbitCoefficient R.c R.origin R.sourceScale) R.depth ≤ 1 := by
  have hm : R.map = perturbIter (orbitCoefficient R.c R.origin R.sourceScale) R.depth := by
    funext z
    unfold SelectedReturn.map
    rw [orbit_normalization_exact _ _ _ _ _ hx,hscale]
    field_simp [orbitScale_ne_zero _ _ _ ha _ hx] <;> ring
  rw [hm] at hi
  exact scaled_ray_selected_budget _ _ q hq hphase hi

/-- Local actual return class with a common coefficient ray and a
univalent concentric target collar. This class is defined on the actual
quadratic restriction; it is not a type of full UPTCR checkpoints. -/
def CollaredRayReturn (R : SelectedReturn) : Prop :=
  0 < R.depth ∧ R.degree = 1 ∧ R.sourceScale ≠ 0 ∧
  (∀ i < R.depth, returnOrbit R.c R.origin i ≠ 0) ∧
  R.targetScale = orbitScale R.c R.origin R.sourceScale R.depth ∧
  R.source = connectedComponentIn (R.map ⁻¹' openDisk) 0 ∧
  ∃ q : ℂ, ‖q‖ = 100 ∧
    (∀ i < R.depth, (q*orbitCoefficient R.c R.origin R.sourceScale i).im = 0 ∧
      0 ≤ (q*orbitCoefficient R.c R.origin R.sourceScale i).re) ∧
    InjOn R.map (connectedComponentIn (R.map ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0)

/-- Full closed-disk estimates, not merely an interior inverse disk.
The smaller numerical budget follows from the collar and ray hypothesis;
the physical source, target and affine scales are retained. -/
theorem collared_ray_return_chart (R : SelectedReturn) (h : CollaredRayReturn R) :
    ∃ f : DiskFunction, R.realizes f ∧ f ∈ diskBounds 2 (1/2) := by
  rcases h with ⟨hn,hd,ha,hx,hscale,hs,q,hq,hphase,hi⟩
  have hq0 : q ≠ 0 := norm_pos_iff.mp (by rw [hq]; norm_num)
  have hb := actual_scaled_ray_budget R q hq0 ha hx hscale hphase hi
  rw [hq] at hb
  exact regular_selected_budget R hn ha hd hx hscale (by linarith) hs

/-- A small budget controls the entire selected component, not just
injectivity in a disk whose relation to that component is unknown. -/
theorem selected_inj_of_budget (b : ℕ → ℂ) (n : ℕ) (h : budget b n ≤ 1/100) :
    InjOn (perturbIter b n) (selectedComponent b n) := by
  let C := selectedComponent b n
  let S := perturbIter b n ⁻¹' openDisk
  have h0 : (0:ℂ) ∈ S := by
    change perturbIter b n 0 ∈ openDisk
    rw [perturb_zero]
    simp [openDisk]
  have hsub : C ⊆ sourceDisk := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset Metric.isOpen_ball
    · exact ⟨0,mem_connectedComponentIn h0,by simp [sourceDisk]⟩
    · intro z hz
      have hz2 : z ∈ Metric.closedBall (0:ℂ) 2 :=
        Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall hz.1
      have hn : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz2
      have hmem : perturbIter b n z ∈ openDisk :=
        connectedComponentIn_subset S 0 hz.2
      have hp : ‖perturbIter b n z‖ < 1 := by
        simpa only [openDisk,Metric.mem_ball,dist_zero_right] using hmem
      have hl := (perturb_two_sided b n h z 0 hn (by simp)).1
      rw [perturb_zero,sub_zero,sub_zero] at hl
      change z ∈ Metric.ball (0:ℂ) 2
      rw [Metric.mem_ball,dist_zero_right]
      linarith
  exact (perturb_injOn b n h).mono (hsub.trans Metric.ball_subset_closedBall)

/-- Nonemptiness at the level of actual local quadratic restrictions:
every actual parameter and every regular anchor admits this explicit
one-step chart. This does not assert that the chart is the entire
marked checkpoint or that its radius is a prescribed source radius. -/
theorem collared_ray_return_exists (c x : ℂ) (hx : x ≠ 0) :
    ∃ R : SelectedReturn, R.c = c ∧ R.origin = x ∧ R.depth = 1 ∧
      CollaredRayReturn R := by
  let a : ℂ := x/10000
  let R₀ : SelectedReturn := ⟨c,1,x,a,2*x*a,∅,1⟩
  let R : SelectedReturn :=
    { R₀ with source := connectedComponentIn (R₀.map ⁻¹' openDisk) 0 }
  have ha : a ≠ 0 := div_ne_zero hx (by norm_num)
  have hregular : ∀ i < R.depth, returnOrbit R.c R.origin i ≠ 0 := by
    intro i hi
    change i < 1 at hi
    have hi0 : i = 0 := by omega
    subst i
    exact hx
  have hscale : R.targetScale = orbitScale R.c R.origin R.sourceScale R.depth := rfl
  let b := orbitCoefficient R.c R.origin R.sourceScale
  have hb0 : b 0 = (1:ℂ)/20000 := by
    change (x/10000)/(2*x) = (1:ℂ)/20000
    field_simp [hx] <;> ring
  have hm : R.map = perturbIter b 1 := by
    funext z
    unfold SelectedReturn.map
    have hA : orbitScale R.c R.origin R.sourceScale R.depth ≠ 0 :=
      orbitScale_ne_zero _ _ _ ha _ hregular
    rw [orbit_normalization_exact _ _ _ _ _ hregular,hscale,add_sub_cancel_left]
    change orbitScale R.c R.origin R.sourceScale R.depth * perturbIter b R.depth z /
      orbitScale R.c R.origin R.sourceScale R.depth = perturbIter b R.depth z
    rw [mul_comm (orbitScale R.c R.origin R.sourceScale R.depth),mul_div_cancel_right₀ _ hA]
  let q : ℂ := 100
  have hq : q ≠ 0 := by norm_num [q]
  have hqn : ‖q‖ = 100 := by norm_num [q]
  let d : ℕ → ℂ := fun i => q*b i
  have hd0 : d 0 = ((1/200:ℝ):ℂ) := by
    dsimp [d,q]
    rw [hb0]
    norm_num [Complex.ofReal_div]
  have hb : budget d 1 ≤ 1/100 := by
    change 0+‖d 0‖ ≤ 1/100
    rw [hd0,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hi := selected_inj_of_budget d 1 hb
  have hC := selected_component_scale b 1 q hq
  have hi' : InjOn (perturbIter b 1)
      (connectedComponentIn (perturbIter b 1 ⁻¹' Metric.ball (0:ℂ) ‖q‖) 0) := by
    intro u hu v hv he
    rw [← hC] at hu hv
    obtain ⟨s,hs,rfl⟩ := hu
    obtain ⟨t,ht,rfl⟩ := hv
    rw [perturb_scale,perturb_scale] at he
    have hst : s=t := hi hs ht (mul_left_cancel₀ hq he)
    rw [hst]
  refine ⟨R,rfl,rfl,rfl,by change 0 < (1:ℕ); omega,rfl,ha,hregular,hscale,rfl,q,hqn,?_,?_⟩
  · intro i hi
    change i < 1 at hi
    have hi0 : i=0 := by omega
    subst i
    change (d 0).im = 0 ∧ 0 ≤ (d 0).re
    rw [hd0]
    norm_num
  · rw [hm]
    exact hi'

/-- The uniform quantitative analytic clause is discharged for arrays
of actual collared ray returns, with constants independent of labels
and return depths. The quantifier is over actual polynomial returns;
no full marked topology is asserted here. -/
theorem collared_ray_atlas_uniform (R : ℕ → ℕ → SelectedReturn)
    (h : ∀ j k, CollaredRayReturn (R j k)) :
    H3NormalizedReturnAtlas.H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY R := by
  refine ⟨fun _ => 2,fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩,?_⟩
  exact fun j k => collared_ray_return_chart (R j k) (h j k)

/-- A common subsequence retains all the actual local inverse graphs
in this collared ray class. This is local analytic graph compactness,
not a reconstruction theorem for the full UPTCR marked records. -/
theorem collared_ray_atlas_limit (R : ℕ → ℕ → SelectedReturn)
    (h : ∀ j k, CollaredRayReturn (R j k)) :
    NormalizedGraphCompactness R :=
  normalized_graph_compactness_of_uniform R (collared_ray_atlas_uniform R h)

end
end H3PositiveReturnBudget
