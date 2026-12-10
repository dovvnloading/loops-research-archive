import DecorationTwoSidedImpressions
import StationaryFiberDynamics
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Boundary-anchor rigidity of actual quadratic inverse limits

The physical filled set may have nonempty interior. A Julia-boundary
anchor, rather than empty interior of the entire filled set, excludes
nonconstant analytic limits of long inverse branches. The normal-family
extraction interface is explicit; the escape and rigidity steps are proved.
-/

namespace DecorationBoundaryAnchor

set_option maxHeartbeats 2000000

open Set Filter Topology QuadraticEscape LoopsStationaryFiberDynamics

/-- Exact potential of an actual finite inverse, not a model branch. -/
theorem inverse_escape_weight (c z y : ℂ) (n : ℕ)
    (h : orbit c n z = y) :
    escape c z = weight n * escape c y := by
  rw [← h, escape_iterate, weight, ← mul_assoc, ← mul_pow]
  norm_num

theorem orbit_filled_iff (c z : ℂ) (n : ℕ) :
    orbit c n z ∈ quadraticFilled c ↔ z ∈ quadraticFilled c := by
  change escape c (orbit c n z) = 0 ↔ escape c z = 0
  rw [escape_iterate]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · intro h
    rw [h, mul_zero]

theorem orbit_open (c : ℂ) (n : ℕ) : IsOpenMap (orbit c n) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih =>
    change IsOpenMap ((fun z : ℂ => z^2+c) ∘ orbit c n)
    exact (LoopsQuadraticCylinderCensus.quadratic_open c).comp ih

/-- An inverse over a genuine Julia point preserves boundary membership,
even when the filled locus has Fatou interiors. -/
theorem inverse_preserves_julia_anchor (c z y : ℂ) (n : ℕ)
    (h : orbit c n z = y) (hy : y ∈ frontier (quadraticFilled c)) :
    z ∈ frontier (quadraticFilled c) := by
  have hclosed := (quadratic_filled_compact c).isClosed
  change y ∈ closure (quadraticFilled c) ∧ y ∉ interior (quadraticFilled c) at hy
  rw [hclosed.closure_eq] at hy
  have hz : z ∈ quadraticFilled c := (orbit_filled_iff c z n).mp (h.symm ▸ hy.1)
  change z ∈ closure (quadraticFilled c) ∧ z ∉ interior (quadraticFilled c)
  refine ⟨subset_closure hz, ?_⟩
  intro hzint
  have ho : IsOpen (orbit c n '' interior (quadraticFilled c)) :=
    orbit_open c n _ isOpen_interior
  have hs : orbit c n '' interior (quadraticFilled c) ⊆ quadraticFilled c := by
    rintro _ ⟨u, hu, rfl⟩
    exact (orbit_filled_iff c u n).mpr (interior_subset hu)
  exact hy.2 (interior_maximal hs ho ⟨z, hzint, h⟩)

/-- For long actual inverse branches, the escape potential tends to
zero pointwise on the target. No boundary regularity is consumed. -/
theorem inverse_limit_maps_filled (c : ℂ) (U : Set ℂ)
    (N : ℕ → ℕ) (φ : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (htime : Tendsto N atTop atTop)
    (hinv : ∀ j x, x ∈ U → orbit c (N j) (φ j x) = x)
    (hconv : ∀ x ∈ U, Tendsto (fun j => φ j x) atTop (𝓝 (g x))) :
    MapsTo g U (quadraticFilled c) := by
  have hcont : Continuous (fun z : ℂ => escape c z) := by
    have hpair : Continuous (fun z : ℂ => (c, z)) :=
      continuous_const.prodMk continuous_id
    change Continuous ((fun x : ℂ × ℂ => escape x.1 x.2) ∘ (fun z : ℂ => (c, z)))
    exact escape_continuous.comp hpair
  intro x hx
  have ht : Tendsto (fun j => escape c (φ j x)) atTop (𝓝 (escape c (g x))) :=
    (hcont.tendsto (g x)).comp (hconv x hx)
  have hzero : Tendsto (fun j => weight (N j) * escape c x) atTop (𝓝 0) := by
    simpa using (weight_tendsto.comp htime).mul (tendsto_const_nhds (x := escape c x))
  have he : (fun j => escape c (φ j x)) =
      (fun j => weight (N j) * escape c x) :=
    funext (fun j => inverse_escape_weight c (φ j x) x (N j) (hinv j x hx))
  rw [he] at ht
  exact tendsto_nhds_unique ht hzero

/-- The Mathlib open mapping theorem rules out a nonconstant
holomorphic map into the filled set whose image touches its boundary. -/
theorem analytic_filled_boundary_anchor_constant (c : ℂ) (U : Set ℂ)
    (g : ℂ → ℂ) (a : ℂ) (ha : a ∈ U)
    (hU : IsOpen U) (hp : IsPreconnected U) (hg : AnalyticOnNhd ℂ g U)
    (hmap : MapsTo g U (quadraticFilled c))
    (hj : g a ∈ frontier (quadraticFilled c)) :
    ∀ x ∈ U, g x = g a := by
  change g a ∈ closure (quadraticFilled c) ∧
    g a ∉ interior (quadraticFilled c) at hj
  rcases hg.is_constant_or_isOpen hp with ⟨w, hw⟩ | hopen
  · intro x hx
    exact (hw x hx).trans (hw a ha).symm
  · have ho : IsOpen (g '' U) := hopen U subset_rfl hU
    have hs : g '' U ⊆ quadraticFilled c := by
      rintro _ ⟨x, hx, rfl⟩
      exact hmap hx
    exact False.elim (hj.2 (interior_maximal hs ho ⟨a, ha, rfl⟩))

/-- The new rigidity step: the anchor lies in the target Julia set.
It remains in the Julia set under every inverse and in the limit.
The target filled set is not assumed to have empty interior. -/
theorem actual_inverse_limit_constant (c : ℂ) (U : Set ℂ)
    (N : ℕ → ℕ) (φ : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (a : ℂ) (ha : a ∈ U) (hj : a ∈ frontier (quadraticFilled c))
    (hU : IsOpen U) (hp : IsPreconnected U) (hg : AnalyticOnNhd ℂ g U)
    (htime : Tendsto N atTop atTop)
    (hinv : ∀ j x, x ∈ U → orbit c (N j) (φ j x) = x)
    (hconv : ∀ x ∈ U, Tendsto (fun j => φ j x) atTop (𝓝 (g x))) :
    ∀ x ∈ U, g x = g a := by
  have hanchor : g a ∈ frontier (quadraticFilled c) := by
    apply isClosed_frontier.mem_of_tendsto (hconv a ha)
    exact Eventually.of_forall (fun j =>
      inverse_preserves_julia_anchor c (φ j a) a (N j) (hinv j a ha) hj)
  exact analytic_filled_boundary_anchor_constant c U g a ha hU hp hg
    (inverse_limit_maps_filled c U N φ g htime hinv hconv) hanchor

/-- Uniform shrinking for an arbitrary family of actual inverse branches
from precisely the normal-family extraction interface. In application
Q is a physical compact suffix cylinder, and analytic compactness on
its common open neighborhood supplies hnormal by Montel.
The proof makes no assumption of a singleton end, of K=J, or of LC. -/
theorem normal_inverse_family_uniform_shrinking {ι : Type*}
    (c : ℂ) (U Q : Set ℂ) (clock : ι → ℕ) (φ : ι → ℂ → ℂ)
    (a : ℂ) (ha : a ∈ U) (hj : a ∈ frontier (quadraticFilled c))
    (hU : IsOpen U) (hp : IsPreconnected U) (hQ : Q ⊆ U)
    (hinv : ∀ i x, x ∈ U → orbit c (clock i) (φ i x) = x)
    (hnormal : ∀ s : ℕ → ι, (∀ j, j ≤ clock (s j)) →
      ∃ g : ℂ → ℂ, ∃ τ : ℕ → ℕ, (∀ j, j ≤ τ j) ∧ AnalyticOnNhd ℂ g U ∧
        (∀ x ∈ U, Tendsto (fun j => φ (s (τ j)) x) atTop (𝓝 (g x))) ∧
        (∀ δ > 0, ∃ M : ℕ, ∀ j ≥ M, ∀ x ∈ Q,
          dist (φ (s (τ j)) x) (g x) < δ)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ i, M ≤ clock i → ∀ x ∈ Q, ∀ y ∈ Q,
      dist (φ i x) (φ i y) < ε := by
  classical
  intro ε he
  by_contra hn
  push_neg at hn
  choose s hs x hx y hy hdist using hn
  obtain ⟨g, τ, hτ, hg, hconv, hunif⟩ := hnormal s hs
  have htime : Tendsto (fun j => clock (s (τ j))) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hj.trans ((hτ j).trans (hs (τ j)))
  have hconst := actual_inverse_limit_constant c U
    (fun j => clock (s (τ j))) (fun j => φ (s (τ j))) g a ha hj hU hp hg
    htime (fun j z hz => hinv (s (τ j)) z hz) hconv
  obtain ⟨M, hM⟩ := hunif (ε/2) (by linarith)
  have h1 := hM M le_rfl (x (τ M)) (hx (τ M))
  have h2 := hM M le_rfl (y (τ M)) (hy (τ M))
  rw [hconst _ (hQ (hx (τ M)))] at h1
  rw [hconst _ (hQ (hy (τ M)))] at h2
  have ht := dist_triangle (φ (s (τ M)) (x (τ M))) (g a)
    (φ (s (τ M)) (y (τ M)))
  rw [dist_comm (g a)] at ht
  have hb := hdist (τ M)
  linarith

end DecorationBoundaryAnchor
