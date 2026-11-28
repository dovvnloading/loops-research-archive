import Mathlib
import QuadraticEscape
import QuadraticMonotoneFiberTopology

/-!
# A common recurrent core fixes the parameter of a quadratic polynomial

We work with the actual maps `z ↦ z ^ 2 + c`, and with the actual
bounded-critical-orbit locus.  A common nonempty compact set onto-invariant
for the first map and forward-invariant for the second already determines
the constant term. The endpoint gives a connected neighborhood basis in
the true Mandelbrot set under an explicit monotone quotient hypothesis.

No two-parameter critical-orbit secants, generators, telescopes, Green
density assumptions, or external geometric fiber identifications occur.
-/

namespace QuadraticRecurrentFingerprint

open Set Topology Filter

noncomputable section

def quad (c z : ℂ) : ℂ := z ^ 2 + c

def mandelbrot : Set ℂ :=
  {c | ∃ B : ℝ, ∀ n : ℕ, ‖QuadraticEscape.orbit c n 0‖ ≤ B}

/-- The compact core need not be a Julia set, backward-invariant, or
identified with a labelled critical orbit. Onto-invariance is asymmetric. -/
def HasCommonCore (c d : ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ K.Nonempty ∧
    quad c '' K = K ∧ MapsTo (quad d) K K

/-- An actual compact onto-recurrent set cannot be preserved by two distinct
constant terms in the same normalized quadratic family. -/
theorem parameter_eq_of_common_core (c d : ℂ) (K : Set ℂ)
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hc : quad c '' K = K) (hd : MapsTo (quad d) K K) : c = d := by
  by_contra hcd
  have ht : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
  let t : ℂ := d - c
  let height : ℂ → ℝ := fun z => (z * t⁻¹).re
  have hheight : Continuous height := by
    exact Complex.continuous_re.comp (continuous_id.mul continuous_const)
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hKne hheight.continuousOn
  have hzimage : z ∈ quad c '' K := by
    rw [hc]
    exact hz
  obtain ⟨w, hw, hzw⟩ := hzimage
  have hnext : z + t ∈ K := by
    have he : quad d w = z + t := by
      dsimp [quad, t] at hzw ⊢
      rw [← hzw]
      ring
    rw [← he]
    exact hd hw
  have hle : height (z + t) ≤ height z := hmax hnext
  have hincrement : height (z + t) = height z + 1 := by
    dsimp [height]
    calc
      ((z + t) * t⁻¹).re = (z * t⁻¹ + t * t⁻¹).re := by
        congr 1
        ring
      _ = (z * t⁻¹ + 1).re := by
        rw [mul_inv_cancel₀ (by simpa only [t] using ht)]
      _ = (z * t⁻¹).re + 1 := by simp
  rw [hincrement] at hle
  linarith

/-- The recurrence-spectrum common-core test determines the parameter. -/
theorem parameter_eq_of_hasCommonCore (c d : ℂ)
    (h : HasCommonCore c d) : c = d := by
  obtain ⟨K, hK, hne, hc, hd⟩ := h
  exact parameter_eq_of_common_core c d K hK hne hc hd

/-- The actual Mandelbrot set is closed, by the already-checked escape theorem. -/
theorem mandelbrot_isClosed : IsClosed mandelbrot := by
  have he : mandelbrot =
      {c : ℂ | QuadraticEscape.parameterEscape c = 0} := by
    ext c
    exact (QuadraticEscape.parameterEscape_zero_iff c).symm
  rw [he]
  exact isClosed_eq QuadraticEscape.parameterEscape_continuous continuous_const

theorem mandelbrot_norm_le_three {c : ℂ}
    (hc : c ∈ mandelbrot) : ‖c‖ ≤ 3 := by
  have hz : QuadraticEscape.escape c 0 = 0 :=
    (QuadraticEscape.escape_zero_iff_bounded c 0).mpr hc
  have hbound := QuadraticEscape.escape_zero_orbit_bound c 0 hz 2
  have hsecond : ‖c ^ 2 + c‖ ≤ 1 + ‖c‖ := by
    simpa [QuadraticEscape.orbit] using hbound
  have hnorm : ‖c‖ ^ 2 ≤ ‖c ^ 2 + c‖ + ‖c‖ := by
    calc
      ‖c‖ ^ 2 = ‖(c ^ 2 + c) - c‖ := by
        rw [add_sub_cancel_right, norm_pow]
      _ ≤ ‖c ^ 2 + c‖ + ‖c‖ := norm_sub_le _ _
  nlinarith [norm_nonneg c]

theorem mandelbrot_isCompact : IsCompact mandelbrot := by
  apply (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset mandelbrot_isClosed
  intro c hc
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    mandelbrot_norm_le_three hc

instance : CompactSpace mandelbrot :=
  isCompact_iff_compactSpace.mp mandelbrot_isCompact

/-- All parameters in the given fiber possess a common compact recurrent core.
The core may depend on the fiber parameter; no equality is preassumed. -/
def CommonCoreOnFiber {Y : Type*} (q : mandelbrot → Y)
    (c : mandelbrot) : Prop :=
  ∀ d : mandelbrot, q d = q c → HasCommonCore (c : ℂ) (d : ℂ)

/-- Actual parameter fibers satisfying the common-core criterion are trivial. -/
theorem fiber_singleton_of_common_core
    {Y : Type*} (q : mandelbrot → Y)
    (c : mandelbrot) (hcore : CommonCoreOnFiber q c) :
    q ⁻¹' ({q c} : Set Y) = {c} := by
  ext d
  constructor
  · intro hd
    have hqd : q d = q c := hd
    have heq : (c : ℂ) = (d : ℂ) :=
      parameter_eq_of_hasCommonCore _ _ (hcore d hqd)
    exact Subtype.ext heq.symm
  · intro hd
    change d = c at hd
    subst d
    rfl

/-- The new actual-family core criterion implies a connected open
neighborhood basis at the genuine parameter, not just a quotient label. -/
theorem locallyConnectedAt_of_common_core
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : mandelbrot → Y) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hf : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    (c : mandelbrot) (hcore : CommonCoreOnFiber q c) :
    ∀ U ∈ 𝓝 c, ∃ V : Set mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V := by
  exact LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hsurj hf c (fiber_singleton_of_common_core q c hcore)

end
end QuadraticRecurrentFingerprint
