import QuadraticRecurrentFingerprint

/-!
# The unlabelled omega-limit set of the actual quadratic critical orbit

This module uses the cluster set at infinity of the sequence
`n ↦ (z ↦ z² + c)^[n](0)`. It proves compactness and ONTO invariance
of this set for every parameter with bounded critical orbit. A shared
critical omega-limit set determines the quadratic parameter. This yields
an explicit conditional pointwise Mandelbrot local-connectivity theorem
under a monotone quotient whose fibers preserve the unlabelled footprint.

It does NOT posit or identify a canonical combinatorial pinched-disk
quotient and does NOT assert constancy on any presently open fiber.
-/

namespace QuadraticRecurrentOmega

open Set Topology Filter
open QuadraticRecurrentFingerprint

noncomputable section

/-- The genuine unlabeled cluster set of the critical orbit at infinity. -/
def criticalOmega (c : ℂ) : Set ℂ :=
  {z | MapClusterPt z atTop (fun n : ℕ => QuadraticEscape.orbit c n 0)}

theorem criticalOmega_isClosed (c : ℂ) : IsClosed (criticalOmega c) := by
  have heq : criticalOmega c =
      ⋂ n : ℕ, closure ((fun k : ℕ => QuadraticEscape.orbit c k 0) '' Set.Ici n) := by
    ext z
    simpa only [criticalOmega, Set.mem_setOf_eq, Set.mem_iInter] using
      (mapClusterPt_atTop_iff_forall_mem_closure
        (x := fun k : ℕ => QuadraticEscape.orbit c k 0) (a := z))
  rw [heq]
  exact isClosed_iInter fun _ => isClosed_closure

/-- Every bounded critical orbit has a nonempty asymptotic footprint. -/
theorem criticalOmega_nonempty (c : ℂ) (hc : c ∈ mandelbrot) :
    (criticalOmega c).Nonempty := by
  obtain ⟨B, hB⟩ := hc
  have hb : ∀ n : ℕ,
      QuadraticEscape.orbit c n 0 ∈ Metric.closedBall (0 : ℂ) B := by
    intro n
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB n
  obtain ⟨z, _, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hb
  exact ⟨z, MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt⟩

/-- The critical cluster set is compact for an actual Mandelbrot parameter. -/
theorem criticalOmega_isCompact (c : ℂ) (hc : c ∈ mandelbrot) :
    IsCompact (criticalOmega c) := by
  obtain ⟨B, hB⟩ := hc
  apply (isCompact_closedBall (0 : ℂ) B).of_isClosed_subset
    (criticalOmega_isClosed c)
  intro z hz
  obtain ⟨φ, _, hlim⟩ := hz.tendsto_subseq
  apply Metric.isClosed_closedBall.mem_of_tendsto hlim
  exact Eventually.of_forall (fun n => by
    simpa only [Metric.mem_closedBall, dist_zero_right, Function.comp_apply] using hB (φ n))

private theorem quad_continuous (c : ℂ) : Continuous (quad c) := by
  unfold quad
  fun_prop

/-- Surjectivity is not needed here: every critical omega-point maps
forward to another omega-point. -/
theorem criticalOmega_forward (c z : ℂ)
    (hz : z ∈ criticalOmega c) :
    quad c z ∈ criticalOmega c := by
  obtain ⟨φ, hφ, hlim⟩ := hz.tendsto_subseq
  have hmapped : Tendsto
      (fun n => quad c (QuadraticEscape.orbit c (φ n) 0))
      atTop (𝓝 (quad c z)) :=
    (quad_continuous c).continuousAt.tendsto.comp hlim
  have hnext : StrictMono (fun n : ℕ => φ n + 1) := by
    intro a b hab
    exact Nat.add_lt_add_right (hφ hab) 1
  have hlimnext : Tendsto
      (fun n => QuadraticEscape.orbit c (φ n + 1) 0)
      atTop (𝓝 (quad c z)) := by
    simpa only [QuadraticEscape.orbit, quad] using hmapped
  exact MapClusterPt.of_comp hnext.tendsto_atTop hlimnext.mapClusterPt

/-- A recurrent point has a recurrent predecessor: the key ONTO
statement, obtained by taking compact subsequential limits of
predecessors along the same actual critical orbit. -/
theorem criticalOmega_predecessor (c z : ℂ)
    (hc : c ∈ mandelbrot) (hz : z ∈ criticalOmega c) :
    ∃ w ∈ criticalOmega c, quad c w = z := by
  obtain ⟨B, hB⟩ := hc
  obtain ⟨φ, hφ, hzlim⟩ := hz.tendsto_subseq
  have hpositive (n : ℕ) : 0 < φ (n + 1) := by
    have h := hφ (show 0 < n + 1 by omega)
    omega
  let ψ : ℕ → ℕ := fun n => φ (n + 1) - 1
  have hψ : StrictMono ψ := by
    intro i j hij
    have h := hφ (show i + 1 < j + 1 by omega)
    have hi := hpositive i
    dsimp [ψ]
    omega
  have hbounded (n : ℕ) :
      QuadraticEscape.orbit c (ψ n) 0 ∈ Metric.closedBall (0 : ℂ) B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB (ψ n)
  obtain ⟨w, _, τ, hτ, hwlim⟩ :=
    (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hbounded
  have hwomega : w ∈ criticalOmega c :=
    MapClusterPt.of_comp (hψ.comp hτ).tendsto_atTop hwlim.mapClusterPt
  have hmap : Tendsto
      (fun n => quad c (QuadraticEscape.orbit c (ψ (τ n)) 0))
      atTop (𝓝 (quad c w)) :=
    (quad_continuous c).continuousAt.tendsto.comp hwlim
  have hshift : Tendsto
      (fun n => QuadraticEscape.orbit c (φ (n + 1)) 0)
      atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).2 hzlim
  have hsub : Tendsto
      (fun n => QuadraticEscape.orbit c (φ (τ n + 1)) 0)
      atTop (𝓝 z) := hshift.comp hτ.tendsto_atTop
  have heq (n : ℕ) :
      quad c (QuadraticEscape.orbit c (ψ (τ n)) 0) =
        QuadraticEscape.orbit c (φ (τ n + 1)) 0 := by
    have hp := hpositive (τ n)
    have hn : ψ (τ n) + 1 = φ (τ n + 1) := by
      dsimp [ψ]
      omega
    rw [← hn]
    rfl
  have hwz : quad c w = z := by
    apply tendsto_nhds_unique hmap
    simpa only [heq] using hsub
  exact ⟨w, hwomega, hwz⟩

/-- Onto-invariance of the UNLABELLED recurrent footprint for the actual
quadratic critical orbit. This is stronger than forward invariance. -/
theorem criticalOmega_image_eq (c : ℂ) (hc : c ∈ mandelbrot) :
    quad c '' criticalOmega c = criticalOmega c := by
  apply Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    exact criticalOmega_forward c w hw
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := criticalOmega_predecessor c z hc hz
    exact ⟨w, hw, hzw⟩

/-- Two bounded quadratic parameters sharing the same UNLABELLED
critical omega-limit set must be equal. No orbit matching or conjugacy
is assumed. -/
theorem parameter_eq_of_equal_criticalOmega
    (c d : ℂ) (hc : c ∈ mandelbrot)
    (hshared : criticalOmega c = criticalOmega d) : c = d := by
  have hdmap : MapsTo (quad d) (criticalOmega c) (criticalOmega c) := by
    intro z hz
    rw [hshared] at hz ⊢
    exact criticalOmega_forward d z hz
  exact parameter_eq_of_common_core c d (criticalOmega c)
    (criticalOmega_isCompact c hc) (criticalOmega_nonempty c hc)
    (criticalOmega_image_eq c hc) hdmap

/-- A monotone fiber is required to share only the UNLABELLED cluster set,
not an enumeration or holomorphic conjugacy. -/
def SameOmegaOnFiber {Y : Type*} (q : mandelbrot → Y)
    (c : mandelbrot) : Prop :=
  ∀ d : mandelbrot, q d = q c →
    criticalOmega (d : ℂ) = criticalOmega (c : ℂ)

/-- The critical omega-limit footprint criterion trivializes the
actual fiber of the specified map on the genuine Mandelbrot set. -/
theorem fiber_singleton_of_same_omega
    {Y : Type*} (q : mandelbrot → Y)
    (c : mandelbrot) (hconstant : SameOmegaOnFiber q c) :
    q ⁻¹' ({q c} : Set Y) = {c} := by
  ext d
  constructor
  · intro hd
    have hqd : q d = q c := hd
    have hEq : (d : ℂ) = (c : ℂ) :=
      parameter_eq_of_equal_criticalOmega (d : ℂ) (c : ℂ)
        d.property (hconstant d hqd)
    exact Subtype.ext hEq
  · intro hd
    change d = c at hd
    subst d
    rfl

/-- The unlabelled omega-limit criterion yields a connected-neighborhood
basis at c in the ACTUAL Mandelbrot set, given an explicit continuous
monotone quotient onto a locally connected Hausdorff target. -/
theorem locallyConnectedAt_of_same_omega
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : mandelbrot → Y) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hf : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    (c : mandelbrot) (hconstant : SameOmegaOnFiber q c) :
    ∀ U ∈ 𝓝 c, ∃ V : Set mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V := by
  exact LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hsurj hf c (fiber_singleton_of_same_omega q c hconstant)


/-- Two different parameters cannot even forward-preserve the same
actual critical recurrent footprint. Thus a specific recurrent point
of c must be mapped OUTSIDE that footprint by the other quadratic. -/
theorem exists_omega_exit_of_distinct
    (c d : ℂ) (hc : c ∈ mandelbrot) (hne : c ≠ d) :
    ∃ z ∈ criticalOmega c, quad d z ∉ criticalOmega c := by
  by_contra hn
  have hd : MapsTo (quad d) (criticalOmega c) (criticalOmega c) := by
    intro z hz
    by_contra hout
    exact hn ⟨z, hz, hout⟩
  exact hne (parameter_eq_of_common_core c d (criticalOmega c)
    (criticalOmega_isCompact c hc) (criticalOmega_nonempty c hc)
    (criticalOmega_image_eq c hc) hd)

/-- A one-sided footprint condition, weaker than equality of two
omega-limit sets: only the fixed set Omega(c) is tested under f_d. -/
def PreservesOmegaOnFiber {Y : Type*} (q : mandelbrot → Y)
    (c : mandelbrot) : Prop :=
  ∀ d : mandelbrot, q d = q c →
    MapsTo (quad (d : ℂ)) (criticalOmega (c : ℂ)) (criticalOmega (c : ℂ))

/-- One-sided forward preservation of the base critical omega-limit set
by all parameters in a fiber forces that fiber to be a singleton. -/
theorem fiber_singleton_of_preserved_omega
    {Y : Type*} (q : mandelbrot → Y)
    (c : mandelbrot) (hpres : PreservesOmegaOnFiber q c) :
    q ⁻¹' ({q c} : Set Y) = {c} := by
  ext d
  constructor
  · intro hd
    have hqd : q d = q c := hd
    have heq : (c : ℂ) = (d : ℂ) :=
      parameter_eq_of_common_core _ _ (criticalOmega (c : ℂ))
        (criticalOmega_isCompact (c : ℂ) c.property)
        (criticalOmega_nonempty (c : ℂ) c.property)
        (criticalOmega_image_eq (c : ℂ) c.property)
        (hpres d hqd)
    exact Subtype.ext heq.symm
  · intro hd
    change d = c at hd
    subst d
    rfl

/-- STRONGER MLC ENDPOINT: it is enough that each parameter in the
explicit monotone fiber forward-preserves the base critical footprint.
Equality of omega-limit sets of distinct orbits is NOT a hypothesis. -/
theorem locallyConnectedAt_of_preserved_omega
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : mandelbrot → Y) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hf : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    (c : mandelbrot) (hpres : PreservesOmegaOnFiber q c) :
    ∀ U ∈ 𝓝 c, ∃ V : Set mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V := by
  exact LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hsurj hf c (fiber_singleton_of_preserved_omega q c hpres)

end
end QuadraticRecurrentOmega
