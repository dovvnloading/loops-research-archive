import DecorationBoundaryAnchor

/-!
# Interior returns and the repelling exceptional address

The common domain can be the original open puzzle interior. A family of
selected inverses need not extend over the whole closed puzzle.
Finite pre-fixed boundary vertices and the radial trace law give a compact
interior core for all sufficiently late right-symbol returns. The constant
left address is treated using a backward-neighborhood expansion estimate.
No exclusion of all critical values from the original target is assumed.
-/

namespace DecorationInteriorReturns

set_option maxHeartbeats 1000000

open Set Metric Function QuadraticEscape DecorationBoundaryAnchor

/-- If a closed cylinder touches the root boundary along a landed lateral
ray, its entire lower radial segment retains the boundary vertex. The
frontier classification excludes contact with the higher root equipotential. -/
theorem radial_contact_yields_vertex {Θ : Type*}
    (P Q B : Set ℂ) (R : Set Θ) (ψ : Θ → ℝ → ℂ)
    (hQ : IsClosed Q)
    (hfront : ∀ z ∈ Q ∩ frontier P,
      z ∈ B ∨ ∃ θ ∈ R, ∃ h > 0, ψ θ h = z)
    (htrace : ∀ θ ∈ R, ∀ h > 0, ψ θ h ∈ Q →
      ∀ t > 0, t ≤ h → ψ θ t ∈ Q)
    (hland : ∀ θ ∈ R, ∃ b ∈ B, ∀ ε > 0, ∃ δ > 0,
      ∀ t > 0, t < δ → dist (ψ θ t) b < ε)
    (hmeet : (Q ∩ frontier P).Nonempty) : (Q ∩ B).Nonempty := by
  obtain ⟨z, hz⟩ := hmeet
  rcases hfront z hz with hb | ⟨θ, hθ, h, hh, he⟩
  · exact ⟨z, hz.1, hb⟩
  · obtain ⟨b, hb, hlim⟩ := hland θ hθ
    have hzray : ψ θ h ∈ Q := he.symm ▸ hz.1
    refine ⟨b, ?_, hb⟩
    rw [← hQ.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hlim ε hε
    let t := min h δ / 2
    have ht : 0 < t := div_pos (lt_min hh hδ) (by norm_num)
    have hth : t ≤ h := by
      dsimp [t]
      linarith [min_le_left h δ]
    have htd : t < δ := by
      dsimp [t]
      linarith [min_le_right h δ]
    exact ⟨ψ θ t, htrace θ hθ h hh hzray t ht hth,
      by simpa only [dist_comm] using hd t ht htd⟩

/-- A boundary-touching vertex has already reached the fixed dividing
point at the declared clock. A right child excludes that point, hence
the whole cylinder is compactly located in the root interior. -/
theorem right_clock_cylinder_interior
    (c α : ℂ) (P Q B Right : Set ℂ) (N : ℕ)
    (hsub : Q ⊆ P) (hα : α ∉ Right)
    (hcontact : (Q ∩ frontier P).Nonempty → (Q ∩ B).Nonempty)
    (hvertex : ∀ b ∈ B, orbit c N b = α)
    (himage : MapsTo (orbit c N) Q Right) :
    Q ⊆ interior P := by
  intro z hz
  by_contra hnot
  have hzfront : z ∈ frontier P := ⟨subset_closure (hsub hz), hnot⟩
  obtain ⟨b, hb⟩ := hcontact ⟨z, hz, hzfront⟩
  have hm : orbit c N b ∈ Right := himage hb.1
  rw [hvertex b hb.2] at hm
  exact hα hm

/-- Late occurrences of the right symbol, shifted by the finite vertex
clock d, give arbitrarily high actual return clocks to one interior core.
The core may be a finite union of physical suffix cylinders. -/
theorem late_right_compact_returns
    (c : ℂ) (q d : ℕ) (hq : 0 < q) (ω : ℕ → Bool)
    (E B : Set ℂ)
    (hright : ∀ M : ℕ, ∃ k ≥ M, ω k = true)
    (hcore : ∀ n, ω (n+d) = true → MapsTo (orbit c (q*n)) E B) :
    ∀ M : ℕ, ∃ n, M ≤ q*n ∧ MapsTo (orbit c (q*n)) E B := by
  intro M
  obtain ⟨k, hk, hrightk⟩ := hright (M+d)
  let n := k-d
  have hn : M ≤ n := by dsimp [n]; omega
  have he : n+d = k := by dsimp [n]; omega
  have hmul : n ≤ q*n := by
    calc
      n = 1*n := by simp
      _ ≤ q*n := Nat.mul_le_mul_right n (by omega)
  exact ⟨n, hn.trans hmul, hcore n (by rw [he]; exact hrightk)⟩

/-- A pair can use any common late return to a compact subset of the
original interior. Inverse agreement is proved using injectivity on
the actual full closed prefix cylinder, not postulated. -/
theorem interior_return_collapse {ι : Type*}
    (c : ℂ) (U B E : Set ℂ) (clock : ι → ℕ)
    (Q : ι → Set ℂ) (φ : ι → ℂ → ℂ)
    (hBU : B ⊆ U) (hE : ∀ i, E ⊆ Q i)
    (hinj : ∀ i, InjOn (orbit c (clock i)) (Q i))
    (hmap : ∀ i, MapsTo (φ i) U (Q i))
    (hinv : ∀ i z, z ∈ U → orbit c (clock i) (φ i z) = z)
    (hsmall : ∀ ε > 0, ∃ M : ℕ, ∀ i, M ≤ clock i →
      ∀ x ∈ B, ∀ y ∈ B, dist (φ i x) (φ i y) < ε)
    (hreturn : ∀ x ∈ E, ∀ y ∈ E, ∀ M : ℕ, ∃ i, M ≤ clock i ∧
      orbit c (clock i) x ∈ B ∧ orbit c (clock i) y ∈ B) :
    E.Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨M, hM⟩ := hsmall (dist x y) (dist_pos.mpr hne)
  obtain ⟨i, hi, hxB, hyB⟩ := hreturn x hx y hy M
  have ex : φ i (orbit c (clock i) x) = x :=
    hinj i (hmap i (hBU hxB)) (hE i hx) (hinv i _ (hBU hxB))
  have ey : φ i (orbit c (clock i) y) = y :=
    hinj i (hmap i (hBU hyB)) (hE i hy) (hinv i _ (hBU hyB))
  have h := hM i hi _ hxB _ hyB
  rw [ex, ey] at h
  exact (lt_irrefl _ h)

/-- The normal-family input now concerns only the original open puzzle
interior. Any family of simultaneous compact interior returns forces a
singleton end, even without common extensions across the frontier. -/
theorem normal_interior_return_collapse {ι : Type*}
    (c : ℂ) (U B E : Set ℂ) (clock : ι → ℕ)
    (Q : ι → Set ℂ) (φ : ι → ℂ → ℂ)
    (a : ℂ) (ha : a ∈ U)
    (hj : a ∈ frontier (LoopsStationaryFiberDynamics.quadraticFilled c))
    (hU : IsOpen U) (hp : IsPreconnected U) (hBU : B ⊆ U)
    (hE : ∀ i, E ⊆ Q i)
    (hinj : ∀ i, InjOn (orbit c (clock i)) (Q i))
    (hmap : ∀ i, MapsTo (φ i) U (Q i))
    (hinv : ∀ i z, z ∈ U → orbit c (clock i) (φ i z) = z)
    (hnormal : ∀ s : ℕ → ι, (∀ j, j ≤ clock (s j)) →
      ∃ g : ℂ → ℂ, ∃ τ : ℕ → ℕ, (∀ j, j ≤ τ j) ∧ AnalyticOnNhd ℂ g U ∧
        (∀ x ∈ U, Filter.Tendsto (fun j => φ (s (τ j)) x) Filter.atTop (nhds (g x))) ∧
        (∀ δ > 0, ∃ M : ℕ, ∀ j ≥ M, ∀ x ∈ B,
          dist (φ (s (τ j)) x) (g x) < δ))
    (hreturn : ∀ x ∈ E, ∀ y ∈ E, ∀ M : ℕ, ∃ i, M ≤ clock i ∧
      orbit c (clock i) x ∈ B ∧ orbit c (clock i) y ∈ B) :
    E.Subsingleton := by
  exact interior_return_collapse c U B E clock Q φ hBU hE hinj hmap hinv
    (normal_inverse_family_uniform_shrinking c U B clock φ a ha hj
      hU hp hBU hinv hnormal) hreturn

/-- A positive initial distance cannot remain in a repelling ball.
The hypothesis is backward-local: whenever the next point is close,
the previous distance is smaller by the factor rho. It therefore
also prevents re-entry after exit. -/
theorem eventually_outside_repelling_ball (z : ℕ → ℂ)
    (α : ℂ) (r ρ : ℝ) (hρ : 1 < ρ)
    (h0 : z 0 ≠ α)
    (hstep : ∀ n, dist (z (n+1)) α < r →
      ρ * dist (z n) α ≤ dist (z (n+1)) α) :
    ∃ N : ℕ, ∀ n ≥ N, r ≤ dist (z n) α := by
  have hd : 0 < dist (z 0) α := dist_pos.mpr h0
  have hex : ∃ n, r ≤ dist (z n) α := by
    by_contra hn
    push Not at hn
    have hg : ∀ n, ρ^n * dist (z 0) α ≤ dist (z n) α := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          ρ^(n+1) * dist (z 0) α =
              ρ * (ρ^n * dist (z 0) α) := by rw [pow_succ]; ring
          _ ≤ ρ * dist (z n) α :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ dist (z (n+1)) α := hstep n (hn (n+1))
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (r / dist (z 0) α) hρ
    have hlarge := (div_lt_iff₀ hd).mp hn'
    exact (not_lt_of_ge ((hlarge.le).trans (hg n))) (hn n)
  obtain ⟨N, hN⟩ := hex
  have hstay (n : ℕ) (hn : r ≤ dist (z n) α) :
      r ≤ dist (z (n+1)) α := by
    by_contra hnot
    have hs := hstep n (lt_of_not_ge hnot)
    have hm : dist (z n) α ≤ ρ * dist (z n) α := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hρ.le (show 0 ≤ dist (z n) α from dist_nonneg))
    exact hnot (hn.trans (hm.trans hs))
  have hall : ∀ k, r ≤ dist (z (N+k)) α := by
    intro k
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      simpa only [Nat.add_succ] using hstay (N+k) ih
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hall k

/-- Removing a neighborhood of the unique root-frontier point of a
compact exceptional end gives a compact subset of the original interior. -/
theorem punctured_end_compact_core (P E : Set ℂ) (α : ℂ) (r : ℝ)
    (hr : 0 < r) (hc : IsCompact E) (hsub : E ⊆ P)
    (hfront : E ∩ frontier P ⊆ {α}) :
    IsCompact (E ∩ (ball α r)ᶜ) ∧ E ∩ (ball α r)ᶜ ⊆ interior P := by
  refine ⟨hc.inter_right isOpen_ball.isClosed_compl, ?_⟩
  intro z hz
  by_contra hnot
  have hb : z ∈ frontier P := ⟨subset_closure (hsub hz.1), hnot⟩
  have he : z = α := mem_singleton_iff.mp (hfront ⟨hz.1, hb⟩)
  apply hz.2
  rw [he]
  exact mem_ball_self hr

/-- The all-left exceptional end is forced to be a point: any two
nonfixed points eventually return simultaneously to the punctured
interior core; then connectedness rules out a two-point remainder. -/
theorem repelling_exceptional_end_singleton
    (c α : ℂ) (q : ℕ) (hq : 0 < q)
    (P E : Set ℂ) (Q : ℕ → Set ℂ) (φ : ℕ → ℂ → ℂ)
    (r ρ : ℝ) (hr : 0 < r) (hρ : 1 < ρ)
    (hα : α ∈ E) (hc : IsCompact E) (hp : IsPreconnected E)
    (hsub : E ⊆ P) (hfront : E ∩ frontier P ⊆ {α})
    (hforward : ∀ n, MapsTo (orbit c (q*n)) E E)
    (hrep : ∀ z ∈ E, dist (orbit c q z) α < r →
      ρ * dist z α ≤ dist (orbit c q z) α)
    (hE : ∀ n, E ⊆ Q n)
    (hinj : ∀ n, InjOn (orbit c (q*n)) (Q n))
    (hmap : ∀ n, MapsTo (φ n) (interior P) (Q n))
    (hinv : ∀ n z, z ∈ interior P → orbit c (q*n) (φ n z) = z)
    (hsmall : ∀ ε > 0, ∃ M : ℕ, ∀ n, M ≤ q*n →
      ∀ x ∈ E ∩ (ball α r)ᶜ, ∀ y ∈ E ∩ (ball α r)ᶜ,
        dist (φ n x) (φ n y) < ε) :
    E = {α} := by
  let B := E ∩ (ball α r)ᶜ
  have hBU : B ⊆ interior P := (punctured_end_compact_core P E α r hr hc hsub hfront).2
  have hout (z : ℂ) (hz : z ∈ E) (hne : z ≠ α) :
      ∃ N, ∀ n ≥ N, orbit c (q*n) z ∈ B := by
    obtain ⟨N, hN⟩ := eventually_outside_repelling_ball
      (fun n => orbit c (q*n) z) α r ρ hρ (by simpa [orbit] using hne) (by
        intro n hn
        change dist (orbit c (q*(n+1)) z) α < r at hn
        change ρ * dist (orbit c (q*n) z) α ≤ dist (orbit c (q*(n+1)) z) α
        rw [Nat.mul_succ, LoopsSaturatedTelescope.quadratic_orbit_add] at hn ⊢
        exact hrep _ (hforward n hz) hn)
    refine ⟨N, ?_⟩
    intro n hn
    exact ⟨hforward n hz, fun hb => (not_lt_of_ge (hN n hn)) (mem_ball.mp hb)⟩
  have hpunct : (E \ {α}).Subsingleton := by
    apply interior_return_collapse c (interior P) B (E \ {α})
      (fun n : ℕ => q*n) Q φ hBU (fun n _ hz => hE n hz.1) hinj hmap hinv hsmall
    intro x hx y hy M
    obtain ⟨Nx, hNx⟩ := hout x hx.1 (fun h => hx.2 (mem_singleton_iff.mpr h))
    obtain ⟨Ny, hNy⟩ := hout y hy.1 (fun h => hy.2 (mem_singleton_iff.mpr h))
    let n := max M (max Nx Ny)
    have hmul : n ≤ q*n := by
      calc
        n = 1*n := by simp
        _ ≤ q*n := Nat.mul_le_mul_right n (by omega)
    exact ⟨n, (le_max_left _ _).trans hmul,
      hNx n ((le_max_left Nx Ny).trans (le_max_right M _)),
      hNy n ((le_max_right Nx Ny).trans (le_max_right M _))⟩
  apply Subset.antisymm
  · intro z hz
    apply mem_singleton_iff.mpr
    by_contra hne
    have hpair : E ⊆ ({α,z} : Set ℂ) := by
      intro u hu
      by_cases he : u = α
      · exact Or.inl he
      · exact Or.inr (mem_singleton_iff.mpr (hpunct
          ⟨hu, fun h => he (mem_singleton_iff.mp h)⟩
          ⟨hz, fun h => hne (mem_singleton_iff.mp h)⟩))
    exact hne (PrimeEndSectorFilters.connected_two_point_set E α z hp hpair hα hz).symm
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    exact hα


/-- A connected open target containing filled and exterior points
has an actual Julia-boundary anchor. -/
theorem interior_julia_anchor_of_inside_outside (c : ℂ) (U : Set ℂ)
    (hp : IsPreconnected U)
    (hi : (U ∩ LoopsStationaryFiberDynamics.quadraticFilled c).Nonempty)
    (ho : (U ∩ (LoopsStationaryFiberDynamics.quadraticFilled c)ᶜ).Nonempty) :
    ∃ a ∈ U, a ∈ frontier (LoopsStationaryFiberDynamics.quadraticFilled c) := by
  let K := LoopsStationaryFiberDynamics.quadraticFilled c
  have hc : IsClosed K := (LoopsStationaryFiberDynamics.quadratic_filled_compact c).isClosed
  by_contra hn
  push Not at hn
  have hcov : U ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hk : x ∈ K
    · left
      by_contra hnot
      exact hn x hx ⟨subset_closure hk, hnot⟩
    · exact Or.inr hk
  have hd : Disjoint (interior K) Kᶜ := by
    exact Set.disjoint_left.mpr (fun _ hx hy => hy (interior_subset hx))
  rcases IsPreconnected.subset_or_subset isOpen_interior hc.isOpen_compl hd hcov hp with h | h
  · obtain ⟨x, hx, hxK⟩ := ho
    exact hxK (interior_subset (h hx))
  · obtain ⟨x, hx, hxK⟩ := hi
    exact h hx hxK

/-- Finitely many actual root vertices with pre-fixed orbits have one
common g-clock; the individual clocks need not be multiples of q. -/
theorem finite_vertex_common_clock (c α : ℂ) (B : Set ℂ) (q : ℕ)
    (hq : 0 < q) (hB : B.Finite) (hfix : α^2+c = α)
    (hvertex : ∀ b ∈ B, ∃ m : ℕ, orbit c m b = α) :
    ∃ d : ℕ, ∀ b ∈ B, orbit c (q*d) b = α := by
  classical
  letI : Fintype ↥B := hB.fintype
  have he : ∀ b : ↥B, ∃ m : ℕ, orbit c m b.val = α :=
    fun b => hvertex b.val b.property
  choose m hm using he
  let d := Finset.univ.sup m
  have hf : ∀ n : ℕ, orbit c n α = α := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (orbit c n α)^2+c = α
      rw [ih, hfix]
  refine ⟨d, ?_⟩
  intro b hb
  let v : ↥B := ⟨b,hb⟩
  have hmd : m v ≤ d := Finset.le_sup (Finset.mem_univ v)
  have hdq : d ≤ q*d := by
    calc
      d = 1*d := by simp
      _ ≤ q*d := Nat.mul_le_mul_right d (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hmd.trans hdq)
  rw [hk, LoopsSaturatedTelescope.quadratic_orbit_add]
  change orbit c k (orbit c (m v) v.val) = α
  rw [hm v, hf k]

/-- Repulsion follows from the actual derivative, not an assumed
metric contraction of the full puzzle map. -/
theorem repelling_derivative_local (F : ℂ → ℂ) (α mu : ℂ)
    (hfix : F α = α) (hder : HasDerivAt F mu α) (hmu : 1 < ‖mu‖) :
    ∃ r ρ : ℝ, 0 < r ∧ 1 < ρ ∧
      ∀ z : ℂ, dist z α < r → ρ * dist z α ≤ dist (F z) α := by
  let ε := (‖mu‖-1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have herr := hder.isLittleO.def hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp herr
  refine ⟨r, ‖mu‖-ε, hr, by dsimp [ε]; linarith, ?_⟩
  intro z hz
  have he := hball (show z ∈ ball α r from mem_ball.mpr hz)
  change ‖F z - F α - (z-α) • mu‖ ≤ ε * ‖z-α‖ at he
  have ht := norm_sub_le (F z - F α) (F z - F α - (z-α) • mu)
  rw [sub_sub_cancel, norm_smul, hfix] at ht
  rw [hfix] at he
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith only [he, ht]

/-- Compactness and injectivity on the actual invariant end upgrade
the derivative-local estimate to the backward-local one. No inverse
regularity across the entire puzzle boundary is required. -/
theorem compact_repelling_backward_local (F : ℂ → ℂ) (α : ℂ)
    (E : Set ℂ) (hc : IsCompact E) (hα : α ∈ E)
    (hF : Continuous F) (hfix : F α = α) (hinj : InjOn F E)
    (r₀ ρ : ℝ) (hr₀ : 0 < r₀)
    (hlocal : ∀ z ∈ E, dist z α < r₀ → ρ * dist z α ≤ dist (F z) α) :
    ∃ r > 0, ∀ z ∈ E, dist (F z) α < r → ρ * dist z α ≤ dist (F z) α := by
  let B := E ∩ (ball α r₀)ᶜ
  have hB : IsCompact B := hc.inter_right isOpen_ball.isClosed_compl
  have ha : α ∉ F '' B := by
    rintro ⟨z, hz, he⟩
    have hz' : z = α := hinj hz.1 hα (he.trans hfix.symm)
    exact hz.2 (by rw [hz']; exact mem_ball_self hr₀)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hB.image hF).isClosed.isOpen_compl α ha
  refine ⟨r, hr, ?_⟩
  intro z hz hnear
  apply hlocal z hz
  by_contra hnot
  have hzB : z ∈ B := ⟨hz, fun h => hnot (mem_ball.mp h)⟩
  exact (hball (mem_ball.mpr hnear)) ⟨z, hzB, rfl⟩

/-- In the actual quadratic setting a repelling derivative at the
fixed anchor supplies exactly the neighborhood estimate consumed by
the exceptional-end theorem. -/
theorem quadratic_repelling_backward_local (c α mu : ℂ) (q : ℕ)
    (E : Set ℂ) (hc : IsCompact E) (hα : α ∈ E)
    (hfix : orbit c q α = α) (hder : HasDerivAt (orbit c q) mu α)
    (hmu : 1 < ‖mu‖) (hinj : InjOn (orbit c q) E) :
    ∃ r ρ : ℝ, 0 < r ∧ 1 < ρ ∧
      ∀ z ∈ E, dist (orbit c q z) α < r →
        ρ * dist z α ≤ dist (orbit c q z) α := by
  obtain ⟨r₀, ρ, hr₀, hρ, hl⟩ := repelling_derivative_local (orbit c q) α mu hfix hder hmu
  obtain ⟨r, hr, h⟩ := compact_repelling_backward_local (orbit c q) α E hc hα
    (LoopsSaturatedTelescope.quadratic_orbit_continuous c q) hfix hinj r₀ ρ hr₀
    (fun z _ hz => hl z hz)
  exact ⟨r, ρ, hr, hρ, h⟩

end DecorationInteriorReturns
