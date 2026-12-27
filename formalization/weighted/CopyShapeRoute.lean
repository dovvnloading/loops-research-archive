import DisjointDiscShrinking
import MandelbrotFibers

/-!
# From the shape of nested copies to small connected neighborhoods

Let `C n` be nested sets of parameters around `c`, each containing the fiber of `c`, and let `H n`
be a part of `C n` that the next set `C (n + 1)` does not meet.  In the intended use `C n` are the
small copies of the Mandelbrot set around an infinitely renormalizable `c`, and `H n` is the main
component of `C n`.

If infinitely many `C n` are not large compared with a disc inside their own `H n`, then the
discs are disjoint, their areas force the diameters of the `C n` to zero, the fiber of `c` is a
point, and `c` has small connected neighborhoods.

The existence of the copies, and the comparison of each copy with a disc in its main component, are
hypotheses.
-/

open Set Filter Topology

namespace CopyShapeRoute

open PortraitRigidity

/-- Nested sets of parameters around `c` that contain the fiber of `c`, with a part `core n` of each
that the next one does not meet. -/
structure CopyNest (c : QuadraticTwinMLC.mandelbrot) (C core : ℕ → Set ℂ) : Prop where
  antitone : Antitone C
  bounded : Bornology.IsBounded (C 0)
  fiber_subset : ∀ n, fiber c ⊆ C n
  core_subset : ∀ n, core n ⊆ C n \ C (n + 1)

/-- At infinitely many levels the diameter of `C n` is at most `K` times the radius of some disc in
its core. -/
def BoundedShape (C core : ℕ → Set ℂ) (K : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ (a : ℂ) (r : ℝ), 0 < r ∧ Metric.ball a r ⊆ core n ∧ Metric.diam (C n) ≤ K * r

theorem tendsto_diam {c : QuadraticTwinMLC.mandelbrot} {C core : ℕ → Set ℂ}
    (h : CopyNest c C core) {K : ℝ} (hK : BoundedShape C core K) :
    Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧ (⋂ n, C n).Subsingleton := by
  classical
  set S : Set ℕ := {n | ∃ (a : ℂ) (r : ℝ), 0 < r ∧ Metric.ball a r ⊆ core n ∧
    Metric.diam (C n) ≤ K * r} with hS
  have hinf : S.Infinite := Nat.frequently_atTop_iff_infinite.1 hK
  have hex : ∀ n, ∃ p : ℂ × ℝ, n ∈ S → 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ core n ∧
      Metric.diam (C n) ≤ K * p.2 := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨a, r, h1⟩ := hn
      exact ⟨(a, r), fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose p hp using hex
  exact DisjointDiscShrinking.tendsto_diam_of_room (a := fun n => (p n).1) (r := fun n => (p n).2)
    hinf h.antitone h.bounded (fun n hn => (hp n hn).1)
    (fun n hn x hx => (h.core_subset n ((hp n hn).2.1 hx)).1)
    (DisjointDiscShrinking.pairwiseDisjoint_of_subset_sdiff h.antitone
      fun n hn x hx => h.core_subset n ((hp n hn).2.1 hx))
    fun n hn => ⟨n, (hp n hn).2.2⟩

/-- **Copies of bounded shape shrink to their parameter**, and the parameter has a decreasing basis
of connected neighborhoods whose diameters tend to zero. -/
theorem shrinking_connected_nhds_of_boundedShape {c : QuadraticTwinMLC.mandelbrot}
    {C core : ℕ → Set ℂ} (h : CopyNest c C core) {K : ℝ} (hK : BoundedShape C core K) :
    (⋂ n, C n) = {(c : ℂ)} ∧ ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  have h1 := (tendsto_diam h hK).2
  have hc : (c : ℂ) ∈ ⋂ n, C n := mem_iInter.2 fun n => h.fiber_subset n (mem_fiber_self c)
  refine ⟨h1.eq_singleton_of_mem hc, shrinking_connected_nhds_of_fiber c ?_⟩
  refine subset_antisymm (fun d hd => ?_) (singleton_subset_iff.2 (mem_fiber_self c))
  exact h1 (mem_iInter.2 fun n => h.fiber_subset n hd) hc

end CopyShapeRoute
