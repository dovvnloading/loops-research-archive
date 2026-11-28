import PrimeEndSectorRank

/-!
# Effective periodic external prime-end census

A periodic cylinder is sampled once per return block. The sector labels
are pulled back from the root by the actual angular return, not chosen
independently at each depth.
-/

namespace NativePrimeEndPeriodicRank

open Set
open QuadraticEscape
open LoopsDecorationCriticalCycle

variable {X : Type*} [MetricSpace X]

/-- Composition of the same parent transition at successive returns. -/
def power {s : ℕ} (t : Fin s → Fin s) : ℕ → Fin s → Fin s
  | 0 => id
  | k+1 => fun j => power t k (t j)

theorem power_succ_left {s : ℕ} (t : Fin s → Fin s) (k : ℕ) (j : Fin s) :
    power t (k+1) j = t (power t k j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change power t (k+1) (t j) = t (power t (k+1) j)
    rw [ih (t j)]
    rfl

/-- Exact finite descendant census for a repeated return block. -/
def imageLabels {s : ℕ} (t : Fin s → Fin s) (k : ℕ) : Finset (Fin s) :=
  Finset.univ.image (power t k)

theorem mem_imageLabels {s : ℕ} (t : Fin s → Fin s) (k : ℕ) (j : Fin s) :
    j ∈ imageLabels t k ↔ j ∈ Set.range (power t k) := by
  simp [imageLabels, Set.mem_range]

theorem imageLabels_succ_subset {s : ℕ} (t : Fin s → Fin s) (k : ℕ) :
    imageLabels t (k+1) ⊆ imageLabels t k := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨t i, Finset.mem_univ _, rfl⟩

theorem imageLabels_succ_image {s : ℕ} (t : Fin s → Fin s) (k : ℕ) :
    imageLabels t (k+1) = (imageLabels t k).image t := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨power t k i,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      (power_succ_left t k i).symm.trans hi⟩
  · intro hj
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _,
      (power_succ_left t k u).trans ((congrArg t hu).trans he)⟩

theorem imageLabels_stable {s : ℕ} (t : Fin s → Fin s) (k : ℕ)
    (h : imageLabels t (k+1) = imageLabels t k) (d : ℕ) :
    imageLabels t (k+d) = imageLabels t k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, imageLabels_succ_image, ih, ← imageLabels_succ_image, h]

/-- The census stabilizes after at most s repetitions, uniformly in the
return map, even if some root sectors never survive. -/
theorem imageLabels_bound {s : ℕ} (t : Fin s → Fin s) (k : ℕ) :
    imageLabels t (s+k) = imageLabels t s := by
  classical
  have hex : ∃ j ≤ s, imageLabels t (j+1) = imageLabels t j := by
    by_contra hn
    have hlt : ∀ j ≤ s, (imageLabels t (j+1)).card < (imageLabels t j).card := by
      intro j hj
      have hle := Finset.card_le_card (imageLabels_succ_subset t j)
      by_contra hnot
      have he := Finset.eq_of_subset_of_card_le (imageLabels_succ_subset t j) (by omega)
      exact hn ⟨j, hj, he⟩
    have hd : ∀ j ≤ s+1, (imageLabels t j).card+j ≤ s := by
      intro j
      induction j with
      | zero => intro _; simp [imageLabels, power]
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hlt j (by omega)
        omega
    have hbad := hd (s+1) le_rfl
    omega
  obtain ⟨j, hj, he⟩ := hex
  have h1 := imageLabels_stable t j he (s-j)
  have h2 := imageLabels_stable t j he (s+k-j)
  rw [show j+(s-j)=s by omega] at h1
  rw [show j+(s+k-j)=s+k by omega] at h2
  exact h2.trans h1.symm

theorem stationary_ancestor_eq {s : ℕ} (t : Fin s → Fin s) (n k : ℕ) :
    PrimeEndSectorRank.ancestor (fun _ => t) n k = power t k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [PrimeEndSectorRank.ancestor, power, ih]

theorem range_power_bound {s : ℕ} (t : Fin s → Fin s) (k : ℕ) :
    Set.range (power t (s+k)) = Set.range (power t s) := by
  ext j
  rw [← mem_imageLabels, ← mem_imageLabels, imageLabels_bound]

/-- At every depth the survivor labels are already detected by s further
returns. No unknown separating scale enters the stopping test. -/
theorem stationary_live_exact (A : ℕ → Set X) (s : ℕ)
    (B : ℕ → Fin s → Set X) (t : Fin s → Fin s)
    (ha : Antitone A) (hc : ∀ k, IsClosed (A k))
    (hb : ∀ n j, IsCompact (B n j))
    (hstep : ∀ n j, B (n+1) j ⊆ B n (t j))
    (hcover : ∀ n, A n = ⋃ j, B n j)
    (hne : ∀ n j, (B n j).Nonempty)
    (hdisj : ∀ n i j, i ≠ j → Disjoint (B n i) (B n j))
    (n : ℕ) :
    PrimeEndSectorRank.live A B n = Set.range (power t s) := by
  rw [PrimeEndSectorRank.live_eq_ancestor_survivors A B (fun _ => t)
    ha hc hb hstep hcover hne hdisj n]
  ext j
  constructor
  · intro hj
    simpa only [stationary_ancestor_eq] using mem_iInter.mp hj s
  · intro hj
    apply mem_iInter.mpr
    intro k
    rw [stationary_ancestor_eq]
    have hmem : j ∈ Set.range (power t (s+k)) := by
      rw [range_power_bound]
      exact hj
    have hanc : j ∈ Set.range (PrimeEndSectorRank.ancestor (fun _ => t) n (s+k)) := by
      simpa only [stationary_ancestor_eq] using hmem
    obtain ⟨x, hx, hxa⟩ :=
      (PrimeEndSectorRank.contact_iff_ancestor_range A B (fun _ => t)
        hstep hcover hne hdisj n (s+k) j).2 hanc
    have hcontact : (B n j ∩ A (n+k)).Nonempty :=
      ⟨x, hx, ha (by omega : n+k ≤ n+(s+k)) hxa⟩
    have hr := (PrimeEndSectorRank.contact_iff_ancestor_range A B (fun _ => t)
      hstep hcover hne hdisj n k j).1 hcontact
    simpa only [stationary_ancestor_eq] using hr

/-- The stable finite image counts all limiting angles, not merely
the number of root sectors with descendants. -/
theorem stationary_rank_exact (A : ℕ → Set X) (s : ℕ)
    (B : ℕ → Fin s → Set X) (t : Fin s → Fin s)
    (ha : Antitone A) (hc : ∀ k, IsClosed (A k))
    (hb : ∀ n j, IsCompact (B n j))
    (hstep : ∀ n j, B (n+1) j ⊆ B n (t j))
    (hcover : ∀ n, A n = ⋃ j, B n j)
    (hne : ∀ n j, (B n j).Nonempty)
    (hdisj : ∀ n i j, i ≠ j → Disjoint (B n i) (B n j))
    (hsmall : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j x y,
      x ∈ B n j → y ∈ B n j → dist x y < ε) :
    Nonempty (↥(Set.range (power t s)) ≃ ↥(⋂ k, A k)) := by
  obtain ⟨N, hN⟩ := PrimeEndSectorRank.sectors_eventually_separate A s B
    (fun n => (hcover n).subset) hsmall
  have he := PrimeEndSectorRank.live_sector_equiv A B N
    (hcover N).subset (hdisj N) (hN N le_rfl)
  rw [stationary_live_exact A s B t ha hc hb hstep hcover hne hdisj N] at he
  exact he

/-- Canonical label: pull back a root sector under n angular returns. -/
def pulledSector {s : ℕ} (D : X → X) (A : ℕ → Set X)
    (S : Fin s → Set X) (n : ℕ) (j : Fin s) : Set X :=
  A n ∩ (D^[n]) ⁻¹' S j

theorem pulledSector_transport {s : ℕ} (D : X → X) (A : ℕ → Set X)
    (S : Fin s → Set X) (hb : ∀ n, BijOn D (A (n+1)) (A n))
    (n : ℕ) (j : Fin s) :
    D '' pulledSector D A S (n+1) j = pulledSector D A S n j := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(hb n).1 hy.1, ?_⟩
    change (D^[n]) (D y) ∈ S j
    have ht := hy.2
    change (D^[n+1]) y ∈ S j at ht
    simpa only [Function.iterate_succ_apply] using ht
  · intro hx
    obtain ⟨y, hy, he⟩ := (hb n).2.2 hx.1
    refine ⟨y, ⟨hy, ?_⟩, he⟩
    change (D^[n+1]) y ∈ S j
    rw [Function.iterate_succ_apply, he]
    exact hx.2

/-- The parent rule is forced at every depth by the first-return
containment and injectivity of the actual angular return. -/
theorem stationary_parent_transport {s : ℕ} (D : X → X)
    (A : ℕ → Set X) (S : Fin s → Set X) (t : Fin s → Fin s)
    (ha : Antitone A) (hb : ∀ n, BijOn D (A (n+1)) (A n))
    (hfirst : ∀ j, pulledSector D A S 1 j ⊆ pulledSector D A S 0 (t j)) :
    ∀ n j, pulledSector D A S (n+1) j ⊆ pulledSector D A S n (t j) := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih =>
    intro j x hx
    have hxD : D x ∈ pulledSector D A S (n+1) j := by
      rw [← pulledSector_transport D A S hb (n+1) j]
      exact ⟨x, hx, rfl⟩
    have hDy := ih j hxD
    rw [← pulledSector_transport D A S hb n (t j)] at hDy
    obtain ⟨y, hy, he⟩ := hDy
    have hx1 : x ∈ A 1 := ha (by omega) hx.1
    have hy1 : y ∈ A 1 := ha (by omega) hy.1
    have hxy := (hb 0).2.1 hx1 hy1 he.symm
    rw [hxy]
    exact hy

/-- Finite periodic rank and a finite obstruction for the actual
quadratic exterior trace. The root labels are defined from the angular
return of the physical cylinders. No independent stationary incidence
or angular bijectivity is assumed. -/
theorem quadratic_periodic_native_rank {s : ℕ} (c : ℂ) (p : ℕ)
    (D : X → X) (ψ : X × ℝ → ℂ) (A : ℕ → Set X) (H : ℕ → ℝ)
    (Q : ℕ → Set ℂ) (S : Fin s → Set X) (t : Fin s → Fin s)
    (ha : Antitone A) (hc : ∀ k, IsCompact (A k))
    (hH : ∀ k, 0 < H k) (hscale : ∀ k, H k = (2:ℝ)^p * H (k+1))
    (hD : Continuous D)
    (hψ : InjOn ψ {u : X × ℝ | 0 < u.2})
    (hconj : ∀ u : X × ℝ, 0 < u.2 →
      orbit c p (ψ u) = ψ (D u.1, (2:ℝ)^p*u.2))
    (htrace : ∀ k, Q k \ filledLocus c =
      ψ '' PrimeEndSectorFilters.trace (A k) (H k))
    (honto : ∀ k, orbit c p '' Q (k+1) = Q k)
    (hinj : ∀ k, InjOn (orbit c p) (Q (k+1)))
    (hroot : A 0 = ⋃ j, S j)
    (hS : ∀ j, IsCompact (S j))
    (hSne : ∀ j, (S j).Nonempty)
    (hSdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hfirst : ∀ j, pulledSector D A S 1 j ⊆ pulledSector D A S 0 (t j))
    (hsmall : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j x y,
      x ∈ pulledSector D A S n j → y ∈ pulledSector D A S n j → dist x y < ε) :
    (∀ n, PrimeEndSectorRank.live A (pulledSector D A S) n =
      Set.range (power t s)) ∧
    Nonempty (↥(Set.range (power t s)) ≃ ↥(⋂ k, A k)) ∧
    (∀ i j, i ≠ j → i ∈ Set.range (power t s) → j ∈ Set.range (power t s) →
      ∀ θ, ¬ PrimeEndSectorFilters.Cofinal A H θ) := by
  have hb (k : ℕ) : BijOn D (A (k+1)) (A k) := by
    apply quadratic_angular_branch_bijOn c p D ψ (A (k+1)) (A k)
      (H (k+1)) (hH _) hψ hconj (Q (k+1)) (Q k) (htrace _) _ (honto _) (hinj _)
    rw [← hscale k]
    exact htrace k
  let B := pulledSector D A S
  have hmaps : ∀ n, MapsTo (D^[n]) (A n) (A 0) := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      exact ih ((hb n).1 hx)
  have hcover (n : ℕ) : A n = ⋃ j, B n j := by
    ext x
    constructor
    · intro hx
      have ht := hmaps n hx
      rw [hroot] at ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨j, hx, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj.1
  have hcomp (n : ℕ) (j : Fin s) : IsCompact (B n j) :=
    (hc n).inter_right ((hS j).isClosed.preimage (hD.iterate n))
  have hne (n : ℕ) (j : Fin s) : (B n j).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨x, hx⟩ := hSne j
      have hxA : x ∈ A 0 := by
        rw [hroot]
        exact mem_iUnion.mpr ⟨j, hx⟩
      exact ⟨x, hxA, hx⟩
    | succ n ih =>
      change (pulledSector D A S n j).Nonempty at ih
      rw [← pulledSector_transport D A S hb n j] at ih
      obtain ⟨x, y, hy, _⟩ := ih
      exact ⟨y, hy⟩
  have hdisj (n : ℕ) (i j : Fin s) (hij : i ≠ j) : Disjoint (B n i) (B n j) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact Set.disjoint_left.mp (hSdisj i j hij) hi.2 hj.2
  have hstep := stationary_parent_transport D A S t ha hb hfirst
  have hlive := stationary_live_exact A s B t ha (fun k => (hc k).isClosed)
    hcomp hstep hcover hne hdisj
  have hrank := stationary_rank_exact A s B t ha (fun k => (hc k).isClosed)
    hcomp hstep hcover hne hdisj hsmall
  refine ⟨hlive, hrank, ?_⟩
  intro i j hij hi hj
  have hi' : i ∈ PrimeEndSectorRank.live A B 0 := by rw [hlive 0]; exact hi
  have hj' : j ∈ PrimeEndSectorRank.live A B 0 := by rw [hlive 0]; exact hj
  obtain ⟨x, hx, hxA⟩ := hi'
  obtain ⟨y, hy, hyA⟩ := hj'
  have hxy : x ≠ y := by
    intro he
    exact Set.disjoint_left.mp (hdisj 0 i j hij) hx (he.symm ▸ hy)
  exact PrimeEndSectorFilters.two_angles_obstruct A H hH hxy hxA hyA

end NativePrimeEndPeriodicRank
