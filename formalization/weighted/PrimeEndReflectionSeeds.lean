import PrimeEndSignedTransport

/-!
# Reflection seeds and finite-depth endpoint geometry

A real-symmetric positive-height coordinate converts a retained side
into the opposite sign at the reflected angle. A finite doubling
grand-orbit certificate then completes the ordinary impression.
No boundary extension of the exterior coordinate is an input.
-/

namespace PrimeEndReflectionSeeds

open Set Metric PrimeEndSectorFilters PrimeEndImpressionDecomposition
  PrimeEndSignedTransport

/-- The analytic inputs already used in signed impression transport.
The coordinate is still a function only tested at positive height. -/
structure SignedLift (c : ℂ) (ψ : ℝ × ℝ → ℂ) where
  r : ℕ → ℝ
  rpos : ∀ i, 0 < r i
  rmono : Antitone r
  rsmall : ∀ ε > 0, ∃ i, r i < ε
  compactWedge : ∀ θ, IsCompact (closure (ψ '' wedge θ (r 0)))
  cont : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2}
  step : ∀ p : ℝ × ℝ, 0 < p.2 →
    QuadraticEscape.orbit c 1 (ψ p) = ψ (2*p.1,2*p.2)
  period : ∀ p : ℝ × ℝ, 0 < p.2 → ∀ k : ℤ,
    ψ (p.1+(k:ℝ),p.2) = ψ p

/-- Exact reflection of the angular-height domain, including the radial
line. The angular sign reverses and the height is unchanged. -/
theorem reflect_side_mem (s : Bool) (θ ε : ℝ) (p : ℝ × ℝ) :
    (-p.1,p.2) ∈ sideWedge (!s) (-θ) ε ↔ p ∈ sideWedge s θ ε := by
  cases s
  · change ((-θ ≤ -p.1 ∧ -p.1 < -θ+ε) ∧ 0 < p.2 ∧ p.2 < ε) ↔
      ((θ-ε < p.1 ∧ p.1 ≤ θ) ∧ 0 < p.2 ∧ p.2 < ε)
    constructor <;> rintro ⟨⟨ha,hb⟩,hc,hd⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,hc,hd⟩
  · change ((-θ-ε < -p.1 ∧ -p.1 ≤ -θ) ∧ 0 < p.2 ∧ p.2 < ε) ↔
      ((θ ≤ p.1 ∧ p.1 < θ+ε) ∧ 0 < p.2 ∧ p.2 < ε)
    constructor <;> rintro ⟨⟨ha,hb⟩,hc,hd⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,hc,hd⟩

/-- Reflection covariance for signed impressions, valid for any
continuous involution J respecting the positive-height coordinate.
No compactness is needed for this covariance itself. -/
theorem reflected_side_image (ψ : ℝ × ℝ → ℂ)
    (J : ℂ → ℂ) (hJ : Continuous J) (hinv : Function.Involutive J)
    (hsym : ∀ p : ℝ × ℝ, 0 < p.2 → ψ (-p.1,p.2) = J (ψ p))
    (s : Bool) (θ : ℝ) :
    J '' sideImpression ψ s θ = sideImpression ψ (!s) (-θ) := by
  have hforward (t : Bool) (α : ℝ) (z : ℂ)
      (hz : z ∈ sideImpression ψ t α) :
      J z ∈ sideImpression ψ (!t) (-α) := by
    intro ε he
    have hmem : J z ∈ J '' closure (ψ '' sideWedge t α ε) :=
      ⟨z,hz ε he,rfl⟩
    have hcl : J z ∈ closure (J '' (ψ '' sideWedge t α ε)) :=
      image_closure_subset_closure_image hJ hmem
    apply closure_mono _ hcl
    rintro w ⟨u,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨(-p.1,p.2),(reflect_side_mem t α ε p).2 hp,
      hsym p (side_wedge_positive t α ε hp)⟩
  apply Subset.antisymm
  · rintro w ⟨z,hz,rfl⟩
    exact hforward s θ z hz
  · intro w hw
    have h := hforward (!s) (-θ) w hw
    have hw' : J w ∈ sideImpression ψ s θ := by simpa using h
    exact ⟨J w,hw',hinv w⟩

/-- Specialization to genuine complex conjugation. For a real
quadratic parameter the normalized Böttcher coordinate has the
displayed symmetry by uniqueness; that analytic identity is explicit. -/
theorem conjugate_side_impression (ψ : ℝ × ℝ → ℂ)
    (hsym : ∀ p : ℝ × ℝ, 0 < p.2 → ψ (-p.1,p.2) = (starRingEnd ℂ) (ψ p))
    (s : Bool) (θ : ℝ) :
    (starRingEnd ℂ) '' sideImpression ψ s θ = sideImpression ψ (!s) (-θ) :=
  reflected_side_image ψ (starRingEnd ℂ) Complex.continuous_conj
    (fun z => by simp) hsym s θ

/-- One singleton sign at a self-reflecting angular grand orbit is
enough. The value of the reflected seed need not be the original point. -/
theorem self_reflecting_full_of_one_seed (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (D : SignedLift c ψ)
    (hsym : ∀ p : ℝ × ℝ, 0 < p.2 → ψ (-p.1,p.2) = (starRingEnd ℂ) (ψ p))
    (s : Bool) (θ : ℝ) (m n : ℕ) (k : ℤ)
    (hangle : (2:ℝ)^m*θ = (2:ℝ)^n*(-θ)+(k:ℝ))
    (z : ℂ) (hlocal : sideImpression ψ s θ = {z}) :
    fullImpression ψ θ = {z} := by
  have href : sideImpression ψ (!s) (-θ) = {(starRingEnd ℂ) z} := by
    rw [← conjugate_side_impression ψ hsym s θ,hlocal,Set.image_singleton]
  have hseed (t : Bool) : ∃ (η : ℝ) (i j : ℕ) (a : ℤ),
      (2:ℝ)^i*θ = (2:ℝ)^j*η+(a:ℝ) ∧
      ∃ w, sideImpression ψ t η = {w} := by
    by_cases ht : t = s
    · subst t
      exact ⟨θ,0,0,0,by simp,⟨z,hlocal⟩⟩
    · have ht' : t = !s := by cases s <;> cases t <;> simp_all
      rw [ht']
      exact ⟨-θ,m,n,k,hangle,⟨(starRingEnd ℂ) z,href⟩⟩
  obtain ⟨w,hw,hws⟩ := full_impression_of_grand_orbit_seeds c ψ
    D.r D.rpos D.rmono D.rsmall D.compactWedge D.cont D.step D.period θ hseed
  have hz : z ∈ sideImpression ψ s θ := by
    rw [hlocal]
    exact mem_singleton _
  rw [hws s] at hz
  rw [mem_singleton_iff.mp hz]
  exact hw

/-- An actual nondegenerate angular interval containing the prescribed
angle supplies a positive one-sided angular-height wedge at this depth. -/
theorem some_retained_side_of_interval (A : Set ℝ) (H θ l u : ℝ)
    (hp : 0 < H) (hl : l ≤ θ) (hu : θ ≤ u) (hlu : l < u)
    (hA : Icc l u ⊆ A) :
    ∃ s : Bool, ∃ ε > 0, sideWedge s θ ε ⊆ trace A H := by
  by_cases hr : θ < u
  · refine ⟨true,min (u-θ) H,lt_min (sub_pos.mpr hr) hp,?_⟩
    intro p h
    change (θ ≤ p.1 ∧ p.1 < θ+min (u-θ) H) ∧
      0 < p.2 ∧ p.2 < min (u-θ) H at h
    exact ⟨hA ⟨hl.trans h.1.1,by linarith [h.1.2,min_le_left (u-θ) H]⟩,
      h.2.1,(h.2.2.trans_le (min_le_right _ _)).le⟩
  · have hleft : l < θ := by linarith
    refine ⟨false,min (θ-l) H,lt_min (sub_pos.mpr hleft) hp,?_⟩
    intro p h
    change (θ-min (θ-l) H < p.1 ∧ p.1 ≤ θ) ∧
      0 < p.2 ∧ p.2 < min (θ-l) H at h
    exact ⟨hA ⟨by linarith [h.1.1,min_le_left (θ-l) H],h.1.2.trans hu⟩,
      h.2.1,(h.2.2.trans_le (min_le_right _ _)).le⟩

/-- One and the same sign survives at every depth. No compatible
choice of interval label or uniform interval size is assumed. -/
theorem persistent_side_of_nondegenerate_sectors (A : ℕ → Set ℝ)
    (H : ℕ → ℝ) (ha : Antitone A) (hh : Antitone H)
    (hp : ∀ i, 0 < H i) (θ : ℝ)
    (hsect : ∀ i, ∃ l u : ℝ, l ≤ θ ∧ θ ≤ u ∧ l < u ∧ Icc l u ⊆ A i) :
    ∃ s : Bool, ∀ i, ∃ ε > 0, sideWedge s θ ε ⊆ trace (A i) (H i) := by
  let good : Bool → ℕ → Prop := fun s i =>
    ∃ ε > 0, sideWedge s θ ε ⊆ trace (A i) (H i)
  have hdown (s : Bool) {i j : ℕ} (hij : i ≤ j) (hj : good s j) :
      good s i := by
    obtain ⟨ε,hε,hsub⟩ := hj
    refine ⟨ε,hε,?_⟩
    intro p h
    have ht := hsub h
    exact ⟨ha hij ht.1,ht.2.1,ht.2.2.trans (hh hij)⟩
  have hex (i : ℕ) : ∃ s, good s i := by
    obtain ⟨l,u,hl,hu,hlu,hA⟩ := hsect i
    exact some_retained_side_of_interval (A i) (H i) θ l u (hp i) hl hu hlu hA
  by_cases hL : ∀ i, good false i
  · exact ⟨false,hL⟩
  · have hn : ∃ i, ¬ good false i := by
      by_contra h
      apply hL
      intro i
      by_contra hi
      exact h ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hn
    refine ⟨true,?_⟩
    intro j
    obtain ⟨s,hs⟩ := hex (max i j)
    cases s
    · exact False.elim (hi (hdown false (le_max_left i j) hs))
    · exact hdown true (le_max_right i j) hs

/-- Integer divisibility supplies an exact reflected grand-orbit clock
for every dyadic pullback of a rational angle. The equation for θ
avoids division and also permits arbitrary integer lift representatives. -/
theorem self_reflection_rational_certificate (θ : ℝ) (p q j : ℤ)
    (a t : ℕ) (hθ : (2:ℝ)^a*θ*(q:ℝ) = (p:ℝ))
    (hcert : (2:ℤ)^t+1 = j*q) :
    (2:ℝ)^(a+t)*θ = (2:ℝ)^a*(-θ)+((j*p:ℤ):ℝ) := by
  have hc : (2:ℝ)^t+1 = (j:ℝ)*(q:ℝ) := by exact_mod_cast hcert
  have hprod : ((2:ℝ)^t+1)*((2:ℝ)^a*θ) = (j:ℝ)*(p:ℝ) := by
    calc
      _ = (j:ℝ)*((2:ℝ)^a*θ*(q:ℝ)) := by rw [hc]; ring
      _ = _ := by rw [hθ]
  calc
    (2:ℝ)^(a+t)*θ = ((2:ℝ)^t+1)*((2:ℝ)^a*θ)-(2:ℝ)^a*θ := by
      rw [pow_add]
      ring
    _ = (2:ℝ)^a*(-θ)+((j*p:ℤ):ℝ) := by
      rw [hprod]
      push_cast
      ring

/-- Every dyadic pullback of either period-two dividing angle has an
exact reflection certificate, with clocks a+1 and a. -/
theorem thirds_dyadic_reflection (θ : ℝ) (p : ℤ) (a : ℕ)
    (hθ : (2:ℝ)^a*θ*3 = (p:ℝ)) :
    (2:ℝ)^(a+1)*θ = (2:ℝ)^a*(-θ)+(p:ℝ) := by
  simpa using self_reflection_rational_certificate θ p 3 1 a 1
    (by simpa using hθ) (by norm_num)

/-- The concrete endpoint interface. A sector at every depth and a
singleton physical trace produce a seed; reflection and a finite
grand-orbit certificate supply the missing sign. -/
theorem endpoint_full_of_self_reflecting_sectors (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (D : SignedLift c ψ)
    (hsym : ∀ p : ℝ × ℝ, 0 < p.2 → ψ (-p.1,p.2) = (starRingEnd ℂ) (ψ p))
    (A : ℕ → Set ℝ) (H : ℕ → ℝ) (ha : Antitone A) (hh : Antitone H)
    (hp : ∀ i, 0 < H i) (θ : ℝ)
    (hsect : ∀ i, ∃ l u : ℝ, l ≤ θ ∧ θ ≤ u ∧ l < u ∧ Icc l u ⊆ A i)
    (z : ℂ) (hend : (⋂ i, closure (ψ '' trace (A i) (H i))) = {z})
    (m n : ℕ) (k : ℤ)
    (hangle : (2:ℝ)^m*θ = (2:ℝ)^n*(-θ)+(k:ℝ)) :
    fullImpression ψ θ = {z} := by
  obtain ⟨s,hs⟩ := persistent_side_of_nondegenerate_sectors A H ha hh hp θ hsect
  have hne := (side_impression_connected ψ s θ
    D.r D.rpos D.rmono D.rsmall (D.compactWedge θ) D.cont).1
  have hlocal := side_seed_of_singleton_trace ψ s θ A H z hne hs hend
  exact self_reflecting_full_of_one_seed c ψ D hsym s θ m n k hangle z hlocal

/-- Native real period-two dividing-ray endpoints: all preimages of
the thirds admit the one-seed completion at every finite dyadic depth.
No second side, chosen sector label, or ray landing is an input. -/
theorem endpoint_full_of_dyadic_thirds (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (D : SignedLift c ψ)
    (hsym : ∀ p : ℝ × ℝ, 0 < p.2 → ψ (-p.1,p.2) = (starRingEnd ℂ) (ψ p))
    (A : ℕ → Set ℝ) (H : ℕ → ℝ) (ha : Antitone A) (hh : Antitone H)
    (hp : ∀ i, 0 < H i) (θ : ℝ)
    (hsect : ∀ i, ∃ l u : ℝ, l ≤ θ ∧ θ ≤ u ∧ l < u ∧ Icc l u ⊆ A i)
    (z : ℂ) (hend : (⋂ i, closure (ψ '' trace (A i) (H i))) = {z})
    (a : ℕ) (p : ℤ) (hθ : (2:ℝ)^a*θ*3 = (p:ℝ)) :
    fullImpression ψ θ = {z} :=
  endpoint_full_of_self_reflecting_sectors c ψ D hsym A H ha hh hp θ hsect z hend
    (a+1) a p (thirds_dyadic_reflection θ p a hθ)

end PrimeEndReflectionSeeds
