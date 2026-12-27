import QuadraticTwinMLC

/-!
# Three equivalent forms of MLC for this archive's Mandelbrot set

The archive defines `QuadraticTwinMLC.mandelbrot` by the recursive orbit
`QuadraticEscape.orbit` and an explicit norm bound.  This module proves that it is the set
of all `c : ℂ` for which the orbit of `0` under `z ↦ z ^ 2 + c`, written with `Nat.iterate`,
is bounded in the sense of Mathlib.  Hence MLC for the two descriptions is one statement.

It also proves that MLC is the same as the conclusion that the archive's own route aims
for: at every parameter, connected relative neighborhoods whose diameters tend to zero.

**Nothing here proves MLC.**  Each theorem is an identity, an equivalence, or takes local
connectivity or the shrinking neighborhoods as an explicit hypothesis.
-/

open Filter Topology

namespace MandelbrotStandardForm

/-- The recursive orbit is the iteration of `z ↦ z ^ 2 + c`. -/
theorem orbit_eq_iterate (c : ℂ) (n : ℕ) (z : ℂ) :
    QuadraticEscape.orbit c n z = (fun w : ℂ => w ^ 2 + c)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      QuadraticEscape.orbit c (n + 1) z = QuadraticEscape.orbit c n z ^ 2 + c := rfl
      _ = ((fun w : ℂ => w ^ 2 + c)^[n] z) ^ 2 + c := by rw [ih]
      _ = (fun w : ℂ => w ^ 2 + c)^[n + 1] z :=
        (Function.iterate_succ_apply' (fun w : ℂ => w ^ 2 + c) n z).symm

/-- A parameter lies in the archive's set exactly when its critical orbit is bounded. -/
theorem mem_mandelbrot_iff (c : ℂ) :
    c ∈ QuadraticTwinMLC.mandelbrot ↔
      Bornology.IsBounded (Set.range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0) := by
  constructor
  · rintro ⟨B, hB⟩
    refine isBounded_iff_forall_norm_le.2 ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := hB n
    rw [orbit_eq_iterate] at h
    exact h
  · intro h
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 h
    refine ⟨B, fun n => ?_⟩
    rw [orbit_eq_iterate]
    exact hB _ ⟨n, rfl⟩

/-- The archive's Mandelbrot set is the bounded critical-orbit locus in Mathlib's terms. -/
theorem mandelbrot_eq_bounded_orbit :
    QuadraticTwinMLC.mandelbrot =
      {c : ℂ | Bornology.IsBounded
        (Set.range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0)} := by
  ext c
  exact mem_mandelbrot_iff c

/-- MLC for the archive's set and for the bounded-orbit set are one statement. -/
theorem locallyConnectedSpace_iff_bounded_orbit :
    LocallyConnectedSpace QuadraticTwinMLC.mandelbrot ↔
      LocallyConnectedSpace
        {c : ℂ | Bornology.IsBounded
          (Set.range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0)} := by
  rw [mandelbrot_eq_bounded_orbit]

/-- The conclusion of `QuadraticTwinMLC.locallyConnectedAt_of_twin`, from MLC. -/
theorem locallyConnectedAt_of (h : LocallyConnectedSpace QuadraticTwinMLC.mandelbrot)
    (c : QuadraticTwinMLC.mandelbrot) :
    ∀ U ∈ 𝓝 c, ∃ V : Set QuadraticTwinMLC.mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 h c

/-- From MLC, every parameter has a decreasing sequence of connected relatively open
neighborhoods that is a neighborhood basis and whose diameters tend to zero. -/
theorem exists_shrinking_connected_basis_of
    (h : LocallyConnectedSpace QuadraticTwinMLC.mandelbrot)
    (c : QuadraticTwinMLC.mandelbrot) :
    ∃ V : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, IsOpen (V n) ∧ c ∈ V n ∧ IsConnected (V n)) ∧
      (𝓝 c).HasAntitoneBasis V ∧
      Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  obtain ⟨V, hV, hbasis⟩ :=
    (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 h c).exists_antitone_subbasis
  have hbasis' : (𝓝 c).HasAntitoneBasis V := hbasis
  refine ⟨V, hV, hbasis', Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, -, hN⟩ := hbasis'.toHasBasis.mem_iff.1
    (Metric.ball_mem_nhds c (by positivity : (0 : ℝ) < ε / 4))
  refine ⟨N, fun n hn => ?_⟩
  have hle : V n ⊆ V N := hbasis'.antitone hn
  have hsub : V n ⊆ Metric.ball c (ε / 4) := fun x hx => hN (hle hx)
  have hdiam : Metric.diam (V n) ≤ 2 * (ε / 4) :=
    (Metric.diam_mono hsub Metric.isBounded_ball).trans (Metric.diam_ball (by positivity))
  change dist (Metric.diam (V n)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- At one parameter, connected relative neighborhoods whose diameters tend to zero lie
inside any given neighborhood.  Compactness of the set is needed because Mathlib assigns
diameter `0` to unbounded sets. -/
theorem exists_connected_nhds_subset_of_shrinking (c : QuadraticTwinMLC.mandelbrot)
    (V : ℕ → Set QuadraticTwinMLC.mandelbrot)
    (hV : ∀ n, V n ∈ 𝓝 c ∧ IsConnected (V n))
    (hdiam : Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0)) :
    ∀ U ∈ 𝓝 c, ∃ W ∈ 𝓝 c, IsPreconnected W ∧ W ⊆ U := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiam ε hε
  have hsmall : dist (Metric.diam (V N)) 0 < ε := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hsmall
  have hbounded : Bornology.IsBounded (V N) :=
    isCompact_univ.isBounded.subset (Set.subset_univ _)
  refine ⟨V N, (hV N).1, (hV N).2.isPreconnected, fun x hx => hball ?_⟩
  exact Metric.mem_ball.2
    ((Metric.dist_le_diam_of_mem hbounded hx (mem_of_mem_nhds (hV N).1)).trans_lt hsmall)

/-- MLC is exactly the goal of the archive's route, required at every parameter. -/
theorem locallyConnectedSpace_iff_shrinking_connected_nhds :
    LocallyConnectedSpace QuadraticTwinMLC.mandelbrot ↔
      ∀ c : QuadraticTwinMLC.mandelbrot, ∃ V : ℕ → Set QuadraticTwinMLC.mandelbrot,
        (∀ n, V n ∈ 𝓝 c ∧ IsConnected (V n)) ∧
        Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  constructor
  · intro h c
    obtain ⟨V, hV, -, hdiam⟩ := exists_shrinking_connected_basis_of h c
    exact ⟨V, fun n => ⟨(hV n).1.mem_nhds (hV n).2.1, (hV n).2.2⟩, hdiam⟩
  · intro h
    refine locallyConnectedSpace_iff_connected_subsets.2 fun c U hU => ?_
    obtain ⟨V, hV, hdiam⟩ := h c
    exact exists_connected_nhds_subset_of_shrinking c V hV hdiam U hU

end MandelbrotStandardForm
