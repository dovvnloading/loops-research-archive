import DecorationInteriorReturns
import TelescopeConformalInverse

/-!
# Exceptional end without a repelling derivative

Compare a point with its next actual image at a common late return.
This converts the boundary recurrence problem into a fixed-point or
convergence dichotomy. In the parabolic application, the source
Leau-Fatou and immediate-basin criticality conclusions are explicit
inputs. No strict expansion or no-reentry estimate is consumed.
-/

namespace DecorationNeutralReturns

open Set Metric Function QuadraticEscape
open LoopsStationaryFiberDynamics DecorationInteriorReturns

set_option maxHeartbeats 1000000

/-- The actual q-clock iterates of a g-fixed point stay fixed. -/
theorem stride_fixed (c : ℂ) (q : ℕ) (z : ℂ)
    (h : orbit c q z = z) (n : ℕ) : orbit c (q*n) z = z := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [Nat.mul_succ, LoopsSaturatedTelescope.quadratic_orbit_add, ih, h]

/-- The inverse is used only at interior returns. The identity is
derived from injectivity on the actual selected closed cylinder. -/
theorem actual_prefix_inverse_at_return
    (c : ℂ) (q : ℕ) (P E : Set ℂ) (Q : ℕ → Set ℂ) (φ : ℕ → ℂ → ℂ)
    (hE : ∀ n, E ⊆ Q n)
    (hinj : ∀ n, InjOn (orbit c (q*n)) (Q n))
    (hmap : ∀ n, MapsTo (φ n) (interior P) (Q n))
    (hinv : ∀ n z, z ∈ interior P → orbit c (q*n) (φ n z) = z) :
    ∀ n z, z ∈ E → orbit c (q*n) z ∈ interior P →
      φ n (orbit c (q*n) z) = z := by
  intro n z hz hr
  exact hinj n (hmap n hr) (hE n hz) (hinv n _ hr)

/-- The only permitted frontier point is the designated fixed anchor. -/
theorem off_anchor_interior (P E : Set ℂ) (α z : ℂ)
    (hsub : E ⊆ P) (hfront : E ∩ frontier P ⊆ {α})
    (hz : z ∈ E) (hne : z ≠ α) : z ∈ interior P := by
  by_contra hn
  exact hne (mem_singleton_iff.mp
    (hfront ⟨hz, subset_closure (hsub hz), hn⟩))

/-- If a point returns far from the anchor, its next image lies in a
common compact interior target as well. No one-sided or uniform
escape from a neutral fixed point is asserted. -/
theorem compact_orbit_pair_core
    (c : ℂ) (q : ℕ) (P E : Set ℂ) (α : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : IsCompact E) (hα : α ∈ E) (hfix : orbit c q α = α)
    (hsub : E ⊆ P) (hfront : E ∩ frontier P ⊆ {α})
    (hmap : MapsTo (orbit c q) E E) (hinj : InjOn (orbit c q) E) :
    ∃ D : Set ℂ, IsCompact D ∧ D ⊆ interior P ∧
      ∀ z ∈ E, r ≤ dist z α → z ∈ D ∧ orbit c q z ∈ D := by
  let B := E ∩ (ball α r)ᶜ
  have hB := punctured_end_compact_core P E α r hr hc hsub hfront
  let D := B ∪ (orbit c q '' B)
  refine ⟨D, hB.1.union (hB.1.image
    (LoopsSaturatedTelescope.quadratic_orbit_continuous c q)), ?_, ?_⟩
  · intro z hz
    rcases hz with hz | ⟨u, hu, rfl⟩
    · exact hB.2 hz
    · have hne : orbit c q u ≠ α := by
        intro he
        have huα : u = α := hinj hu.1 hα (he.trans hfix.symm)
        exact hu.2 (by rw [huα]; exact mem_ball_self hr)
      exact off_anchor_interior P E α _ hsub hfront (hmap hu.1) hne
  · intro z hz hd
    have hzB : z ∈ B := ⟨hz, fun h => (not_lt_of_ge hd) (mem_ball.mp h)⟩
    exact ⟨Or.inl hzB, Or.inr ⟨z, hzB, rfl⟩⟩

/-- NEW: under compact inverse shrinking on the original interior,
each point of the exceptional end is either g-fixed or converges to
the boundary anchor under forward g-iteration. This uses neither
repulsion nor an eventual-exit assertion. -/
theorem exceptional_fixed_or_converges
    (c : ℂ) (q : ℕ) (P E : Set ℂ) (α : ℂ) (φ : ℕ → ℂ → ℂ)
    (hc : IsCompact E) (hα : α ∈ E) (hfix : orbit c q α = α)
    (hsub : E ⊆ P) (hfront : E ∩ frontier P ⊆ {α})
    (hforward : ∀ n, MapsTo (orbit c (q*n)) E E)
    (hinj : InjOn (orbit c q) E)
    (hleft : ∀ n z, z ∈ E → orbit c (q*n) z ∈ interior P →
      φ n (orbit c (q*n) z) = z)
    (hsmall : ∀ D : Set ℂ, IsCompact D → D ⊆ interior P →
      ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ u ∈ D, ∀ v ∈ D,
        dist (φ n u) (φ n v) < ε)
    (x : ℂ) (hx : x ∈ E) :
    orbit c q x = x ∨
      ∀ r > 0, ∃ M : ℕ, ∀ n ≥ M, dist (orbit c (q*n) x) α < r := by
  by_cases hfixed : orbit c q x = x
  · exact Or.inl hfixed
  · right
    intro r hr
    have hF : MapsTo (orbit c q) E E := by simpa using hforward 1
    obtain ⟨D, hD, hDU, hp⟩ := compact_orbit_pair_core c q P E α r hr
      hc hα hfix hsub hfront hF hinj
    have hdist : 0 < dist x (orbit c q x) := dist_pos.mpr (Ne.symm hfixed)
    obtain ⟨M, hM⟩ := hsmall D hD hDU _ hdist
    refine ⟨M, ?_⟩
    intro n hn
    by_contra hnot
    obtain ⟨hu, hv⟩ := hp _ (hforward n hx) (le_of_not_gt hnot)
    have hcomm : orbit c (q*n) (orbit c q x) =
        orbit c q (orbit c (q*n) x) := by
      calc
        _ = orbit c (q+q*n) x :=
          (LoopsSaturatedTelescope.quadratic_orbit_add c q (q*n) x).symm
        _ = orbit c (q*n+q) x := by rw [Nat.add_comm q (q*n)]
        _ = _ := LoopsSaturatedTelescope.quadratic_orbit_add c (q*n) q x
    rw [← hcomm] at hv
    have hu' := hleft n x hx (hDU hu)
    have hv' := hleft n (orbit c q x) (hF hx) (hDU hv)
    have h := hM n hn _ hu _ hv
    rw [hu', hv'] at h
    exact (lt_irrefl _ h)

/-- At most one fixed point other than the anchor is possible.
The proof uses compact inverse shrinking, not finiteness of a
formal polynomial root table. -/
theorem fixed_off_anchor_subsingleton
    (c : ℂ) (q : ℕ) (P E : Set ℂ) (α : ℂ) (φ : ℕ → ℂ → ℂ)
    (hc : IsCompact E) (hsub : E ⊆ P)
    (hfront : E ∩ frontier P ⊆ {α})
    (hleft : ∀ n z, z ∈ E → orbit c (q*n) z ∈ interior P →
      φ n (orbit c (q*n) z) = z)
    (hsmall : ∀ D : Set ℂ, IsCompact D → D ⊆ interior P →
      ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ u ∈ D, ∀ v ∈ D,
        dist (φ n u) (φ n v) < ε) :
    ({z | z ∈ E ∧ z ≠ α ∧ orbit c q z = z} : Set ℂ).Subsingleton := by
  intro x hx y hy
  by_contra hne
  let r := min (dist x α) (dist y α)
  have hr : 0 < r := lt_min (dist_pos.mpr hx.2.1) (dist_pos.mpr hy.2.1)
  let B := E ∩ (ball α r)ᶜ
  have hB := punctured_end_compact_core P E α r hr hc hsub hfront
  have hxB : x ∈ B :=
    ⟨hx.1, fun h => (not_lt_of_ge (min_le_left _ _)) (mem_ball.mp h)⟩
  have hyB : y ∈ B :=
    ⟨hy.1, fun h => (not_lt_of_ge (min_le_right _ _)) (mem_ball.mp h)⟩
  obtain ⟨M, hM⟩ := hsmall B hB.1 hB.2 _ (dist_pos.mpr hne)
  have hxx : orbit c (q*M) x = x := stride_fixed c q x hx.2.2 M
  have hyy : orbit c (q*M) y = y := stride_fixed c q y hy.2.2 M
  have hlx := hleft M x hx.1 (by rw [hxx]; exact hB.2 hxB)
  have hly := hleft M y hy.1 (by rw [hyy]; exact hB.2 hyB)
  rw [hxx] at hlx
  rw [hyy] at hly
  have h := hM M le_rfl x hxB y hyB
  rw [hlx, hly] at h
  exact (lt_irrefl _ h)

/-- If nontrivial convergent orbits have been excluded by a source
argument, the fixed-or-convergent dichotomy and connectedness
complete the exceptional-end theorem for any multiplier. -/
theorem exceptional_singleton_of_no_nonfixed_convergence
    (c : ℂ) (q : ℕ) (P E : Set ℂ) (α : ℂ) (φ : ℕ → ℂ → ℂ)
    (hc : IsCompact E) (hp : IsPreconnected E) (hα : α ∈ E)
    (hfix : orbit c q α = α) (hsub : E ⊆ P)
    (hfront : E ∩ frontier P ⊆ {α})
    (hforward : ∀ n, MapsTo (orbit c (q*n)) E E)
    (hinj : InjOn (orbit c q) E)
    (hleft : ∀ n z, z ∈ E → orbit c (q*n) z ∈ interior P →
      φ n (orbit c (q*n) z) = z)
    (hsmall : ∀ D : Set ℂ, IsCompact D → D ⊆ interior P →
      ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ u ∈ D, ∀ v ∈ D,
        dist (φ n u) (φ n v) < ε)
    (hno : ∀ z ∈ E, (∀ r > 0, ∃ M : ℕ, ∀ n ≥ M,
      dist (orbit c (q*n) z) α < r) → orbit c q z = z) :
    E = {α} := by
  have hall (z : ℂ) (hz : z ∈ E) : orbit c q z = z := by
    rcases exceptional_fixed_or_converges c q P E α φ hc hα hfix
      hsub hfront hforward hinj hleft hsmall z hz with hf | hv
    · exact hf
    · exact hno z hz hv
  have hsingle := fixed_off_anchor_subsingleton c q P E α φ hc hsub hfront hleft hsmall
  apply Subset.antisymm
  · intro z hz
    apply mem_singleton_iff.mpr
    by_contra hne
    have hpair : E ⊆ ({α,z} : Set ℂ) := by
      intro u hu
      by_cases he : u = α
      · exact Or.inl he
      · exact Or.inr (mem_singleton_iff.mpr
          (hsingle ⟨hu, he, hall u hu⟩ ⟨hz, hne, hall z hz⟩))
    exact hne (PrimeEndSectorFilters.connected_two_point_set E α z hp hpair hα hz).symm
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    exact hα

/-- Every connected Fatou-interior set meeting a closed nested end
lies entirely in that end if all puzzle frontiers avoid int K.
This is actual set containment, not a finite marking assertion. -/
theorem fatou_interior_saturated_in_end
    (c : ℂ) (Q : ℕ → Set ℂ) (E B : Set ℂ)
    (hE : E = ⋂ n, Q n) (hQ : ∀ n, IsClosed (Q n))
    (hfront : ∀ n, Disjoint (interior (quadraticFilled c)) (frontier (Q n)))
    (hp : IsPreconnected B) (hB : B ⊆ interior (quadraticFilled c))
    (hmeet : (E ∩ B).Nonempty) : B ⊆ E := by
  obtain ⟨x, hxE, hxB⟩ := hmeet
  rw [hE] at hxE ⊢
  intro z hz
  apply mem_iInter.mpr
  intro n
  have hdis : Disjoint B (frontier (Q n)) :=
    Set.disjoint_left.mpr (fun _ hu hv =>
      Set.disjoint_left.mp (hfront n) (hB hu) hv)
  exact interior_subset
    (LoopsDecorationCriticalCycle.preconnected_avoids_frontier
      (Q n) B (hQ n) hp hdis ⟨x, mem_iInter.mp hxE n, hxB⟩ hz)

/-- An immediate basin containing a critical point of the actual
return cannot meet an end on which that return is injective.
Its openness is essential to convert derivative zero to a collision. -/
theorem critical_open_basin_disjoint_end
    (c : ℂ) (q : ℕ) (Q : ℕ → Set ℂ) (E B : Set ℂ)
    (hE : E = ⋂ n, Q n) (hQ : ∀ n, IsClosed (Q n))
    (hfront : ∀ n, Disjoint (interior (quadraticFilled c)) (frontier (Q n)))
    (hopen : IsOpen B) (hp : IsPreconnected B)
    (hB : B ⊆ interior (quadraticFilled c))
    (hinj : InjOn (orbit c q) E)
    (v : ℂ) (hv : v ∈ B) (hcrit : deriv (orbit c q) v = 0) :
    Disjoint E B := by
  apply Set.disjoint_left.mpr
  intro x hx hxB
  have hsub := fatou_interior_saturated_in_end c Q E B hE hQ hfront hp hB
    ⟨x, hx, hxB⟩
  have hregular : ∀ j < q, orbit c j v ≠ 0 :=
    LoopsTelescopeRamification.orbit_injOn_no_critical_visits c q B hopen
      (hinj.mono hsub) v hv
  exact ((LoopsTelescopeConformalInverse.orbit_deriv_ne_zero_iff c v q).2 hregular) hcrit

/-- Parabolic application. hbasin is precisely the classical
Leau-Fatou eventual-petal and immediate-basin criticality input.
It is not inferred from neutral multiplier alone in Lean.
Every other step is expressed for the actual quadratic return,
its closed cylinders and their physical Fatou-interior saturation. -/
theorem parabolic_exceptional_end_singleton
    (c : ℂ) (q : ℕ) (P E : Set ℂ) (α : ℂ)
    (Q : ℕ → Set ℂ) (φ : ℕ → ℂ → ℂ)
    (hc : IsCompact E) (hp : IsPreconnected E) (hα : α ∈ E)
    (hfix : orbit c q α = α) (hsub : E ⊆ P)
    (hfront : E ∩ frontier P ⊆ {α})
    (hEnd : E = ⋂ n, Q n) (hQ : ∀ n, IsClosed (Q n))
    (hFatou : ∀ n, Disjoint (interior (quadraticFilled c)) (frontier (Q n)))
    (hforward : ∀ n, MapsTo (orbit c (q*n)) E E)
    (hinj : ∀ n, InjOn (orbit c (q*n)) (Q n))
    (hmap : ∀ n, MapsTo (φ n) (interior P) (Q n))
    (hinv : ∀ n z, z ∈ interior P → orbit c (q*n) (φ n z) = z)
    (hsmall : ∀ D : Set ℂ, IsCompact D → D ⊆ interior P →
      ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ u ∈ D, ∀ v ∈ D,
        dist (φ n u) (φ n v) < ε)
    (hbasin : ∀ x : ℂ, (∀ n, orbit c (q*n) x ≠ α) →
      (∀ r > 0, ∃ M : ℕ, ∀ n ≥ M, dist (orbit c (q*n) x) α < r) →
      ∃ N : ℕ, ∃ B : Set ℂ, IsOpen B ∧ IsPreconnected B ∧
        B ⊆ interior (quadraticFilled c) ∧ orbit c (q*N) x ∈ B ∧
        ∃ v ∈ B, deriv (orbit c q) v = 0) :
    E = {α} := by
  have hEQ (n : ℕ) : E ⊆ Q n := by
    intro z hz
    rw [hEnd] at hz
    exact mem_iInter.mp hz n
  have hI : InjOn (orbit c q) E := by simpa using (hinj 1).mono (hEQ 1)
  have hleft := actual_prefix_inverse_at_return c q P E Q φ hEQ hinj hmap hinv
  apply exceptional_singleton_of_no_nonfixed_convergence c q P E α φ hc hp
    hα hfix hsub hfront hforward hI hleft hsmall
  intro x hx hconv
  by_cases he : x = α
  · simpa only [he] using hfix
  · have hnohit (n : ℕ) : orbit c (q*n) x ≠ α := by
      intro hh
      exact he (hinj n (hEQ n hx) (hEQ n hα)
        (hh.trans (stride_fixed c q α hfix n).symm))
    obtain ⟨N, B, hBopen, hBpre, hBK, hxB, v, hv, hcrit⟩ := hbasin x hnohit hconv
    exact False.elim (Set.disjoint_left.mp
      (critical_open_basin_disjoint_end c q Q E B hEnd hQ hFatou hBopen hBpre
        hBK hI v hv hcrit) (hforward N hx) hxB)

end DecorationNeutralReturns
