import TelescopeCyclicJordan

/-!
# Exhaustion of the actual trapped carrier by selected return components

The outer disk and all successive selected pullbacks are physical sets.
The critical orbit is trapped in the certified large return component.
The signed collision law supplies exact retention of both sheets; no
interior condition on the limiting compact carrier occurs.
-/

namespace LoopsCyclicExhaustion

open Set Function Metric Topology
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsTelescopeRamification LoopsCyclicMargins LoopsCyclicJordan
open LimitingCrestQuadraticReturn ThreeReturnCollar ThreeReturnPhysical
open UniformThreeReturn UniformThreeReturnRenormalization

noncomputable section

def TrappedClosingReturn (c : ℂ) (n : ℕ) (r R : ℝ) : Prop :=
  ClosingReturn c n r R ∧
  (∀ k, orbit c (n*k) 0 ∈ suffixCore c n (ball 0 R) 0) ∧
  orbit c n 0 ≠ 0

def returnDisk (c : ℂ) (n : ℕ) (ρ : ℝ) : ℕ → Set ℂ
  | 0 => ball 0 ρ
  | k+1 => connectedComponentIn (orbit c n ⁻¹' returnDisk c n ρ k) 0

def returnCarrier (c : ℂ) (n : ℕ) (ρ : ℝ) : Set ℂ :=
  ⋂ k, closure (returnDisk c n ρ k)

theorem return_even (c : ℂ) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    orbit c n (-z) = orbit c n z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show k.succ=1+k by omega, quadratic_orbit_add c 1 k (-z),
    quadratic_orbit_add c 1 k z]
  have he : orbit c 1 (-z) = orbit c 1 z := by
    change (-z)^2+c=z^2+c
    ring
  rw [he]

theorem return_component_neg (c : ℂ) {n : ℕ} (hn : 0 < n) (V : Set ℂ)
    (hv : orbit c n 0 ∈ V) :
    MapsTo (fun z : ℂ => -z) (connectedComponentIn (orbit c n ⁻¹' V) 0)
      (connectedComponentIn (orbit c n ⁻¹' V) 0) := by
  let C := connectedComponentIn (orbit c n ⁻¹' V) 0
  have h0 : (0 : ℂ) ∈ C := mem_connectedComponentIn hv
  have hpre : IsPreconnected ((fun z : ℂ => -z) '' C) :=
    isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
  have hs : (fun z : ℂ => -z) '' C ⊆ orbit c n ⁻¹' V := by
    rintro _ ⟨z,hz,rfl⟩
    change orbit c n (-z) ∈ V
    rw [return_even c hn]
    exact connectedComponentIn_subset (orbit c n ⁻¹' V) 0 hz
  have hz : (0 : ℂ) ∈ (fun z : ℂ => -z) '' C := ⟨0,h0,neg_zero⟩
  intro z hzC
  exact hpre.subset_connectedComponentIn hz hs ⟨z,hzC,rfl⟩

theorem returnDisk_mono_radius (c : ℂ) (n : ℕ) {ρ σ : ℝ} (h : ρ ≤ σ) :
    ∀ k, returnDisk c n ρ k ⊆ returnDisk c n σ k := by
  intro k
  induction k with
  | zero => exact ball_subset_ball h
  | succ k ih =>
    exact connectedComponentIn_mono _ (preimage_mono ih)

/-- The entire physical critical orbit at return times stays in
every chosen pullback, by actual surjectivity and the signed fibers. -/
theorem returnDisk_data (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) :
    ∀ k, IsOpen (returnDisk c n ρ k) ∧ IsPreconnected (returnDisk c n ρ k) ∧
      returnDisk c n ρ k ⊆ ball 0 R ∧
      ∀ l, orbit c (n*l) 0 ∈ returnDisk c n ρ k := by
  rcases h with ⟨⟨hn,hr,hrR,hv,hclose,hsign⟩,htrap,hne⟩
  have hball (l : ℕ) : orbit c (n*l) 0 ∈ ball (0:ℂ) r :=
    hclose (subset_closure (htrap l))
  intro k
  induction k with
  | zero =>
    exact ⟨isOpen_ball,(convex_ball _ _).isPreconnected,ball_subset_ball hρR,
      fun l => ball_subset_ball hrρ (hball l)⟩
  | succ k ih =>
    obtain ⟨ho,hc,hsub,hmem⟩ := ih
    let D := returnDisk c n ρ k
    let C := connectedComponentIn (orbit c n ⁻¹' D) 0
    have hvD : orbit c n 0 ∈ D := by simpa using hmem 1
    have hCU : C ⊆ suffixCore c n (ball 0 R) 0 := by
      rw [suffix_zero]
      exact connectedComponentIn_mono _ (preimage_mono hsub)
    have honto : orbit c n '' C = D := orbit_component_image c n D ho hc 0 hvD
    have hcneg := return_component_neg c hn D hvD
    refine ⟨(ho.preimage (quadratic_orbit_continuous c n)).connectedComponentIn,
      isPreconnected_connectedComponentIn,
      fun z hz => ball_subset_ball hrR.le (hclose (subset_closure (hCU hz))), ?_⟩
    intro l
    let w := orbit c (n*l) 0
    have he : orbit c n w = orbit c (n*(l+1)) 0 := by
      dsimp [w]
      rw [Nat.mul_succ, quadratic_orbit_add]
    have hw : orbit c n w ∈ D := by rw [he]; exact hmem (l+1)
    rw [← honto] at hw
    obtain ⟨z,hz,hzw⟩ := hw
    rcases hsign z (hCU hz) w (htrap l) hzw with heq | heq
    · change w ∈ C
      rw [← heq]
      exact hz
    · have hz' := hcneg hz
      have hw' : -z = w := by rw [heq,neg_neg]
      change w ∈ C
      rw [← hw']
      exact hz'

theorem returnDisk_closure_compact (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (k : ℕ) :
    IsCompact (closure (returnDisk c n ρ k)) := by
  apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset isClosed_closure
  exact isClosed_closedBall.closure_subset_iff.mpr
    ((returnDisk_data c h hrρ hρR k).2.2.1.trans ball_subset_closedBall)

/-- The original strict cyclic margin persists at every deeper root
return: the large outer-radius pullback fits inside the small
inner-radius pullback from the preceding depth. -/
theorem returnDisk_interlace (c : ℂ) {n : ℕ} {r R : ℝ}
    (h : TrappedClosingReturn c n r R) :
    ∀ k, closure (returnDisk c n R (k+1)) ⊆ returnDisk c n r k := by
  have hrR := h.1.2.2.1.le
  intro k
  induction k with
  | zero =>
    change closure (connectedComponentIn (orbit c n ⁻¹' ball 0 R) 0) ⊆ ball 0 r
    rw [← suffix_zero]
    exact h.1.2.2.2.2.1
  | succ k ih =>
    let C := returnDisk c n R (k+2)
    let D := returnDisk c n R (k+1)
    have hpre : IsPreconnected C :=
      (returnDisk_data c h hrR le_rfl (k+2)).2.1
    have hzero : (0:ℂ) ∈ C := by
      simpa [orbit] using (returnDisk_data c h hrR le_rfl (k+2)).2.2.2 0
    have hsub : C ⊆ orbit c n ⁻¹' closure D := by
      intro z hz
      exact subset_closure (connectedComponentIn_subset (orbit c n ⁻¹' D) 0 hz)
    have hcl : closure C ⊆ orbit c n ⁻¹' closure D :=
      (isClosed_closure.preimage (quadratic_orbit_continuous c n)).closure_subset_iff.mpr hsub
    change closure C ⊆ connectedComponentIn (orbit c n ⁻¹' returnDisk c n r k) 0
    exact hpre.closure.subset_connectedComponentIn (subset_closure hzero)
      (hcl.trans (preimage_mono ih))

theorem returnDisk_nest (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (k : ℕ) :
    closure (returnDisk c n ρ (k+1)) ⊆ returnDisk c n ρ k :=
  (closure_mono (returnDisk_mono_radius c n hρR (k+1))).trans
    ((returnDisk_interlace c h k).trans (returnDisk_mono_radius c n hrρ k))

theorem returnCarrier_independent_radius (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) :
    returnCarrier c n ρ = returnCarrier c n R := by
  apply Subset.antisymm
  · intro z hz
    exact mem_iInter.mpr fun k => closure_mono (returnDisk_mono_radius c n hρR k)
      (mem_iInter.mp hz k)
  · intro z hz
    exact mem_iInter.mpr fun k => subset_closure
      (returnDisk_mono_radius c n hrρ k
        (returnDisk_interlace c h k (mem_iInter.mp hz (k+1))))

theorem returnCarrier_inside (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (k : ℕ) :
    returnCarrier c n ρ ⊆ returnDisk c n ρ k :=
  (iInter_subset _ (k+1)).trans (returnDisk_nest c h hrρ hρR k)

theorem returnCarrier_compact_preconnected (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) :
    IsCompact (returnCarrier c n ρ) ∧ IsPreconnected (returnCarrier c n ρ) ∧
      (∀ l, orbit c (n*l) 0 ∈ returnCarrier c n ρ) := by
  let D := fun k => closure (returnDisk c n ρ k)
  have hc : ∀ k, IsCompact (D k) := returnDisk_closure_compact c h hrρ hρR
  have hm : Antitone D := antitone_nat_of_succ_le fun k =>
    (returnDisk_nest c h hrρ hρR k).trans subset_closure
  refine ⟨(hc 0).of_isClosed_subset (isClosed_iInter fun k => (hc k).isClosed)
      (iInter_subset D 0),
    LoopsLeastCarrier.directed_carrier_preconnected (D 0) (hc 0) D hc
      (fun k => (returnDisk_data c h hrρ hρR k).2.1.closure)
      (fun k => hm (Nat.zero_le k)) hm.directed_ge, ?_⟩
  intro l
  exact mem_iInter.mpr fun k =>
    subset_closure ((returnDisk_data c h hrρ hρR k).2.2.2 l)

theorem returnDisk_image_closure (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (k : ℕ) :
    orbit c n '' closure (returnDisk c n ρ (k+1)) =
      closure (returnDisk c n ρ k) := by
  let D := returnDisk c n ρ k
  let C := returnDisk c n ρ (k+1)
  have hF := quadratic_orbit_continuous c n
  obtain ⟨ho,hpre,_,hmem⟩ := returnDisk_data c h hrρ hρR k
  have hv : orbit c n 0 ∈ D := by simpa using hmem 1
  have him : orbit c n '' C = D := orbit_component_image c n D ho hpre 0 hv
  have hsub : C ⊆ orbit c n ⁻¹' closure D := by
    intro z hz
    change orbit c n z ∈ closure D
    exact subset_closure (show orbit c n z ∈ D from
      connectedComponentIn_subset (orbit c n ⁻¹' D) 0 hz)
  have hcl : closure C ⊆ orbit c n ⁻¹' closure D :=
    (isClosed_closure.preimage hF).closure_subset_iff.mpr hsub
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact hcl hz
  · apply ((returnDisk_closure_compact c h hrρ hρR (k+1)).image hF).isClosed.closure_subset_iff.mpr
    change D ⊆ orbit c n '' closure C
    rw [← him]
    exact image_mono subset_closure

/-- The nondegenerate compact root is the entire selected inverse
component of itself, and the return is onto it. -/
theorem returnCarrier_saturated (c : ℂ) {n : ℕ} {r R ρ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) :
    let K := returnCarrier c n ρ
    (0:ℂ) ∈ K ∧ orbit c n 0 ∈ K ∧
    orbit c n '' K = K ∧ K = connectedComponentIn (orbit c n ⁻¹' K) 0 := by
  let K := returnCarrier c n ρ
  let D := fun k => closure (returnDisk c n ρ k)
  obtain ⟨hc,hpre,hmem⟩ := returnCarrier_compact_preconnected c h hrρ hρR
  have h0 : (0:ℂ) ∈ K := by simpa [orbit] using hmem 0
  have hv : orbit c n 0 ∈ K := by simpa using hmem 1
  have hm : Antitone D := antitone_nat_of_succ_le fun k =>
    (returnDisk_nest c h hrρ hρR k).trans subset_closure
  have hshift : K = ⋂ k, D (k+1) := by
    apply Subset.antisymm
    · intro z hz
      exact mem_iInter.mpr fun k => mem_iInter.mp hz (k+1)
    · intro z hz
      exact mem_iInter.mpr fun k => hm (Nat.le_succ k) (mem_iInter.mp hz k)
  have hds : Directed (· ⊇ ·) (fun k => D (k+1)) :=
    (show Antitone (fun k => D (k+1)) from fun _ _ hij => hm (Nat.succ_le_succ hij)).directed_ge
  have him : orbit c n '' K = K := by
    calc
      orbit c n '' K = orbit c n '' (⋂ k, D (k+1)) := by rw [hshift]
      _ = ⋂ k, orbit c n '' D (k+1) :=
        LoopsLeastCarrier.directed_image_intersection _ (quadratic_orbit_continuous c n)
          _ (fun k => returnDisk_closure_compact c h hrρ hρR (k+1)) hds
      _ = K := by
        change (⋂ k, orbit c n '' closure (returnDisk c n ρ (k+1))) = K
        simp only [returnDisk_image_closure c h hrρ hρR]
        rfl
  refine ⟨h0,hv,him,Subset.antisymm ?_ ?_⟩
  · apply hpre.subset_connectedComponentIn h0
    intro z hz
    change orbit c n z ∈ K
    rw [← him]
    exact ⟨z,hz,rfl⟩
  · intro z hz
    apply mem_iInter.mpr
    intro k
    have he : connectedComponentIn (orbit c n ⁻¹' K) 0 ⊆ returnDisk c n ρ (k+1) :=
      connectedComponentIn_mono _ (preimage_mono (returnCarrier_inside c h hrρ hρR k))
    exact (returnDisk_nest c h hrρ hρR k) (subset_closure (he hz)) |> subset_closure

/-- Shrinking the actual outer target exhausts every selected stage
in its given physical neighborhood. This also permits arbitrary
closed obstacles disjoint from the limiting selected component. -/
theorem suffix_eventual_margin (c : ℂ) {n : ℕ} {r R : ℝ}
    (h : TrappedClosingReturn c n r R) {j : ℕ} (hj : j ≤ n)
    (U : Set ℂ) (hU : IsOpen U)
    (hK : suffixCore c n (returnCarrier c n R) j ⊆ U) :
    ∃ N : ℕ, ∀ k ≥ N,
      closure (suffixCore c n (returnDisk c n R k) j) ⊆ U := by
  have hrR := h.1.2.2.1.le
  let D := fun k => closure (returnDisk c n R k)
  have hm : Antitone D := antitone_nat_of_succ_le fun k =>
    (returnDisk_nest c h hrR le_rfl k).trans subset_closure
  have hv (k : ℕ) : orbit c n 0 ∈ returnDisk c n R k := by
    simpa using (returnDisk_data c h hrR le_rfl k).2.2.2 1
  obtain ⟨N,hN⟩ := proper_component_eventually_subset (orbit c (n-j))
    (orbit_proper c (n-j)) D (returnDisk_closure_compact c h hrR le_rfl)
    hm (orbit c j 0) (fun k => by rw [suffix_anchor_image c hj]; exact subset_closure (hv k))
    U hU hK
  refine ⟨N,fun k hk => ?_⟩
  exact (suffix_closure_subset c hj isClosed_closure subset_closure (hv k)).trans (hN k hk)

/-- A witness comes from the already-merged physical uniform return
family, with its actual critical orbit, not an assumed carrier record. -/
theorem trapped_closing_return_of_uniform (p : ℕ) (hp : 3 ≤ p) (c : ℝ)
    (hc : PhysicalRenormalization c p) :
    TrappedClosingReturn (c:ℂ) (3*p)
      (3 * criticalValue c p / 20) (criticalValue c p / 6) := by
  have hcanon := hc.collar.toCanonicalCollar
  have hd := hcanon.scale_pos
  have he : suffixCore (c:ℂ) (3*p) (ball 0 (criticalValue c p/6)) 0 =
      physicalSource c p := by
    rw [suffix_zero, orbit_map_eq_iterate]
    change connectedComponentIn ((quadraticMap c)^[3*p] ⁻¹'
      ball 0 (criticalValue c p/6)) 0 = physicalSource c p
    exact (physicalSource_eq_component c p hd (collar_critical_value hcanon)).symm
  refine ⟨closing_return_of_uniform p hp c hc,?_,?_⟩
  · intro k
    rw [he,orbit_map_eq_iterate]
    exact hc.critical_orbit_in_source k
  · rw [orbit_map_eq_iterate]
    change ((quadraticMap c)^[3*p]) 0 ≠ 0
    rw [ThreeReturnParent.quadratic_iterate_zero]
    exact_mod_cast hc.collar.third_return_negative.ne

theorem trapped_closing_return_exists (p : ℕ) (hp : 3 ≤ p) :
    ∃ c : ℝ, TrappedClosingReturn (c:ℂ) (3*p)
      (3 * criticalValue c p / 20) (criticalValue c p / 6) := by
  obtain ⟨c,hc⟩ := exists_uniform_three_return p hp
  exact ⟨c,trapped_closing_return_of_uniform p hp c hc⟩

end
end LoopsCyclicExhaustion
