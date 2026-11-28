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
    exact ih (t j)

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


/-- The stable image is invariant under its parent transition. -/
theorem stable_label_maps {s : ℕ} (t : Fin s → Fin s) :
    MapsTo t (Set.range (power t s)) (Set.range (power t s)) := by
  rintro j ⟨i, rfl⟩
  have h : t (power t s i) ∈ Set.range (power t (s+1)) :=
    ⟨i, power_succ_left t s i⟩
  rw [range_power_bound] at h
  exact h

/-- The true angular return is onto the limiting footprint. -/
theorem angular_return_surj_limit (D : X → X) (A : ℕ → Set X)
    (ha : Antitone A) (hb : ∀ n, BijOn D (A (n+1)) (A n)) :
    SurjOn D (⋂ n, A n) (⋂ n, A n) := by
  intro y hy
  obtain ⟨x, hx, he⟩ := (hb 0).2.2 (mem_iInter.mp hy 0)
  refine ⟨x, mem_iInter.mpr (fun n => ?_), he⟩
  obtain ⟨z, hz, hze⟩ := (hb n).2.2 (mem_iInter.mp hy n)
  have hz1 : z ∈ A 1 := ha (by omega) hz
  have hzx : z = x := (hb 0).2.1 hz1 hx (hze.trans he.symm)
  rw [← hzx]
  exact ha (Nat.le_succ n) hz

/-- The root sector census identifies individual limiting angles, not
just their number. The parent map is conjugate to the inverse angular
return on those very angles. -/
theorem periodic_root_sector_conjugacy {s : ℕ} (D : X → X)
    (A : ℕ → Set X) (S : Fin s → Set X) (t : Fin s → Fin s)
    (ha : Antitone A) (hb : ∀ n, BijOn D (A (n+1)) (A n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hfirst : ∀ j, pulledSector D A S 1 j ⊆ pulledSector D A S 0 (t j))
    (hlive : PrimeEndSectorRank.live A (pulledSector D A S) 0 =
      Set.range (power t s))
    (hrank : Nonempty (↥(Set.range (power t s)) ≃ ↥(⋂ k, A k))) :
    ∃ e : ↥(Set.range (power t s)) ≃ ↥(⋂ k, A k),
      (∀ j, (e j).val ∈ S j.val) ∧
      (∀ j : ↥(Set.range (power t s)),
        D (e ⟨t j.val, stable_label_maps t j.property⟩).val = (e j).val) := by
  classical
  let R := Set.range (power t s)
  let L : Set X := ⋂ k, A k
  have hm (j : ↥R) : (pulledSector D A S 0 j.val ∩ L).Nonempty := by
    have hj : j.val ∈ PrimeEndSectorRank.live A (pulledSector D A S) 0 := by
      rw [hlive]
      exact j.property
    exact hj
  let f : ↥R → ↥L := fun j =>
    ⟨Classical.choose (hm j), (Classical.choose_spec (hm j)).2⟩
  have hmem (j : ↥R) : (f j).val ∈ S j.val :=
    (Classical.choose_spec (hm j)).1.2
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    have hij : (f i).val = (f j).val := congrArg Subtype.val he
    exact Set.disjoint_left.mp (hdisj i.val j.val hne) (hmem i) (hij.symm ▸ hmem j)
  obtain ⟨e0⟩ := hrank
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv e0).1 hf
  let e : ↥R ≃ ↥L := Equiv.ofBijective f ⟨hf, hsurj⟩
  refine ⟨e, hmem, ?_⟩
  intro j
  obtain ⟨x, hx, he⟩ := angular_return_surj_limit D A ha hb (f j).property
  have hchild : x ∈ pulledSector D A S 1 j.val := by
    refine ⟨mem_iInter.mp hx 1, ?_⟩
    change D x ∈ S j.val
    rw [he]
    exact hmem j
  have htx : x ∈ S (t j.val) := (hfirst j.val hchild).2
  obtain ⟨i, hi⟩ := hsurj ⟨x, hx⟩
  have hix : (f i).val = x := congrArg Subtype.val hi
  have hxi : x ∈ S i.val := hix ▸ hmem i
  have hit : i.val = t j.val := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i.val (t j.val) hne) hxi htx
  have hii : i = (⟨t j.val, stable_label_maps t j.property⟩ : ↥R) :=
    Subtype.ext hit
  change D (f ⟨t j.val, stable_label_maps t j.property⟩).val = (f j).val
  rw [← hii, hix]
  exact he

/-- A periodic exterior chain is exactly the survivor chain of the
first-return footprint. This identity is forced by injectivity, rather
than an extra symbolic cylinder assumption. -/
theorem periodic_trace_preimage (D : X → X) (A : ℕ → Set X)
    (ha : Antitone A) (hb : ∀ n, BijOn D (A (n+1)) (A n)) (n : ℕ) :
    A (n+1) = A 1 ∩ D ⁻¹' A n := by
  ext x
  constructor
  · intro hx
    exact ⟨ha (by omega) hx, (hb n).1 hx⟩
  · intro hx
    obtain ⟨y, hy, he⟩ := (hb n).2.2 hx.2
    have hy1 : y ∈ A 1 := ha (by omega) hy
    have hxy : x = y := (hb 0).2.1 hx.1 hy1 he.symm
    rw [hxy]
    exact hy

/-- At a fixed limiting angle, the first-return interior condition
already implies interiority at all depths. -/
theorem fixed_angle_interior_all (D : X → X) (A : ℕ → Set X)
    (ha : Antitone A) (hb : ∀ n, BijOn D (A (n+1)) (A n))
    (hD : Continuous D) (θ : X) (hθ : D θ = θ)
    (hfirst : θ ∈ interior (A 1)) :
    ∀ n, θ ∈ interior (A n) := by
  intro n
  induction n with
  | zero => exact interior_mono (ha (by omega : 0 ≤ 1)) hfirst
  | succ n ih =>
    rw [periodic_trace_preimage D A ha hb n]
    let U := interior (A 1) ∩ D ⁻¹' interior (A n)
    have hU : IsOpen U := isOpen_interior.inter (isOpen_interior.preimage hD)
    have hθU : θ ∈ U := by
      refine ⟨hfirst, ?_⟩
      change D θ ∈ interior (A n)
      rw [hθ]
      exact ih
    have hsub : U ⊆ A 1 ∩ D ⁻¹' A n := by
      intro x hx
      refine ⟨interior_subset hx.1, ?_⟩
      change D x ∈ A n
      exact interior_subset (show D x ∈ interior (A n) from hx.2)
    exact interior_maximal hsub hU hθU

/-- Exact periodic endpoint test at a singleton limiting angle: it is
enough to check interiority at the first return, not all depths. -/
theorem periodic_single_angle_cofinal_iff (D : X → X)
    (A : ℕ → Set X) (H : ℕ → ℝ) (θ : X)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hb : ∀ n, BijOn D (A (n+1)) (A n)) (hD : Continuous D)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hL : (⋂ n, A n) = {θ}) :
    PrimeEndSectorFilters.Cofinal A H θ ↔ θ ∈ interior (A 1) := by
  have hθ : θ ∈ ⋂ n, A n := by rw [hL]; exact mem_singleton θ
  have hDθ : D θ ∈ ⋂ n, A n :=
    mem_iInter.mpr (fun n => (hb n).1 (mem_iInter.mp hθ (n+1)))
  have hfixed : D θ = θ := by
    rw [hL] at hDθ
    exact mem_singleton_iff.mp hDθ
  rw [PrimeEndSectorFilters.whole_trace_cofinal_iff A H θ hc ha hp hh hsmall hθ]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨δ, hd, hs⟩ := h 1
    exact interior_maximal hs Metric.isOpen_ball (Metric.mem_ball_self hd)
  · intro h
    refine ⟨hL, ?_⟩
    intro n
    have hn := fixed_angle_interior_all D A ha hb hD θ hfixed h n
    obtain ⟨δ, hd, hs⟩ := Metric.isOpen_iff.mp isOpen_interior θ hn
    exact ⟨δ, hd, hs.trans interior_subset⟩

/-- The periodic cofinality decision is reduced to the finite stable
label rank and one geometric interior test, even at endpoints. -/
theorem periodic_rank_cofinal_iff {s : ℕ} (D : X → X)
    (A : ℕ → Set X) (H : ℕ → ℝ) (t : Fin s → Fin s)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hb : ∀ n, BijOn D (A (n+1)) (A n)) (hD : Continuous D)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hrank : Nonempty (↥(Set.range (power t s)) ≃ ↥(⋂ k, A k))) :
    (∃ θ, PrimeEndSectorFilters.Cofinal A H θ) ↔
      (Set.range (power t s)).Subsingleton ∧
      (∃ θ ∈ ⋂ k, A k, θ ∈ interior (A 1)) := by
  obtain ⟨e⟩ := hrank
  constructor
  · rintro ⟨θ, hθ⟩
    have ht : θ ∈ ⋂ k, A k := by
      apply mem_iInter.mpr
      intro n
      obtain ⟨δ, hd, hs⟩ :=
        (PrimeEndSectorFilters.reverse_stage_iff (A n) (H n) θ (hp n)).1 (hθ.2 n)
      exact hs (Metric.mem_ball_self hd)
    have hL := ((PrimeEndSectorFilters.whole_trace_cofinal_iff A H θ
      hc ha hp hh hsmall ht).1 hθ).1
    have hsub : (Set.range (power t s)).Subsingleton := by
      intro i hi j hj
      have hLsub := PrimeEndSectorFilters.forward_forces_unique_angle A H θ hp hθ.1
      have hi' : (e ⟨i, hi⟩).val = θ :=
        mem_singleton_iff.mp (hLsub (e ⟨i, hi⟩).property)
      have hj' : (e ⟨j, hj⟩).val = θ :=
        mem_singleton_iff.mp (hLsub (e ⟨j, hj⟩).property)
      have he : e ⟨i, hi⟩ = e ⟨j, hj⟩ := Subtype.ext (hi'.trans hj'.symm)
      exact congrArg Subtype.val (e.injective he)
    exact ⟨hsub, θ, ht, (periodic_single_angle_cofinal_iff D A H θ
      ha hc hb hD hp hh hsmall hL).1 hθ⟩
  · rintro ⟨hsub, θ, ht, hint⟩
    have hL : (⋂ k, A k) = {θ} := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨θ, ht⟩
        have he : i = j := Subtype.ext (hsub i.property j.property)
        rw [he, hj] at hi
        exact mem_singleton_iff.mpr ((congrArg Subtype.val hi).symm)
      · intro hx
        exact (mem_singleton_iff.mp hx).symm ▸ ht
    exact ⟨θ, (periodic_single_angle_cofinal_iff D A H θ
      ha hc hb hD hp hh hsmall hL).2 hint⟩

/-- The root-sector conjugacy is obtained from the physical polynomial
trace data, including its genuine angular bijection. -/
theorem quadratic_periodic_native_conjugacy {s : ℕ} (c : ℂ) (p : ℕ)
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
      x ∈ pulledSector D A S n j → y ∈ pulledSector D A S n j → dist x y < ε)
    (hh : Antitone H) (hheight : ∀ ε > 0, ∃ n, H n < ε) :
    (∃ e : ↥(Set.range (power t s)) ≃ ↥(⋂ k, A k),
      (∀ j, (e j).val ∈ S j.val) ∧
      (∀ j : ↥(Set.range (power t s)),
        D (e ⟨t j.val, stable_label_maps t j.property⟩).val = (e j).val)) ∧
    ((∃ θ, PrimeEndSectorFilters.Cofinal A H θ) ↔
      (Set.range (power t s)).Subsingleton ∧
      (∃ θ ∈ ⋂ k, A k, θ ∈ interior (A 1))) := by
  have hb (k : ℕ) : BijOn D (A (k+1)) (A k) := by
    apply quadratic_angular_branch_bijOn c p D ψ (A (k+1)) (A k)
      (H (k+1)) (hH _) hψ hconj (Q (k+1)) (Q k) (htrace _) _ (honto _) (hinj _)
    rw [← hscale k]
    exact htrace k
  obtain ⟨hlive, hrank, _⟩ := quadratic_periodic_native_rank c p D ψ A H Q S t
    ha hc hH hscale hD hψ hconj htrace honto hinj hroot hS hSne hSdisj hfirst hsmall
  exact ⟨periodic_root_sector_conjugacy D A S t ha hb hSdisj hfirst (hlive 0) hrank,
    periodic_rank_cofinal_iff D A H t ha hc hb hD hH hh hheight hrank⟩


/-- A nonempty connected part of a finite disjoint closed sector cover
belongs to exactly one of its sectors. -/
theorem connected_sector_parent {s : ℕ} (S : Fin s → Set X) (U : Set X)
    (hS : ∀ j, IsClosed (S j))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hU : IsPreconnected U) (hne : U.Nonempty)
    (hcover : U ⊆ ⋃ j, S j) :
    ∃ j, U ⊆ S j := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
  refine ⟨j, ?_⟩
  intro y hy
  by_contra hn
  let V : Set X := ⋃ i : {i : Fin s // i ≠ j}, S i.val
  have hVc : IsClosed V := isClosed_iUnion_of_finite (fun i => hS i.val)
  have hyV : y ∈ V := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
    have hij : i ≠ j := by
      intro he
      exact hn (he ▸ hi)
    exact mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩
  have hUV : U ⊆ S j ∪ V := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    by_cases he : i = j
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, he⟩, hi⟩)
  obtain ⟨z, _, hzS, hzV⟩ := (isPreconnected_closed_iff.mp hU)
    (S j) V (hS j) hVc hUV ⟨x, hx, hj⟩ ⟨y, hy, hyV⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzV
  exact Set.disjoint_left.mp (hdisj i.val j i.property) hi hzS

/-- The finite transition is canonical: connected actual child sectors
in the disjoint root-sector cover determine a unique parent function. -/
theorem canonical_parent_unique {s : ℕ} (D : X → X)
    (A : ℕ → Set X) (S : Fin s → Set X)
    (ha : Antitone A) (hb : BijOn D (A 1) (A 0))
    (hroot : A 0 = ⋃ j, S j)
    (hS : ∀ j, IsCompact (S j))
    (hSne : ∀ j, (S j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hpre : ∀ j, IsPreconnected (pulledSector D A S 1 j)) :
    ∃! t : Fin s → Fin s, ∀ j,
      pulledSector D A S 1 j ⊆ pulledSector D A S 0 (t j) := by
  classical
  have hchild (j : Fin s) : (pulledSector D A S 1 j).Nonempty := by
    obtain ⟨x, hx⟩ := hSne j
    have hxA : x ∈ A 0 := by
      rw [hroot]
      exact mem_iUnion.mpr ⟨j, hx⟩
    obtain ⟨y, hy, he⟩ := hb.2.2 hxA
    refine ⟨y, hy, ?_⟩
    change D y ∈ S j
    rw [he]
    exact hx
  have hex (j : Fin s) : ∃ k, pulledSector D A S 1 j ⊆
      pulledSector D A S 0 k := by
    have hcover : pulledSector D A S 1 j ⊆ ⋃ k, S k := by
      intro x hx
      rw [← hroot]
      exact ha (by omega) hx.1
    obtain ⟨k, hk⟩ := connected_sector_parent S (pulledSector D A S 1 j)
      (fun k => (hS k).isClosed) hdisj (hpre j) (hchild j) hcover
    refine ⟨k, ?_⟩
    intro x hx
    exact ⟨ha (by omega) hx.1, hk hx⟩
  choose t ht using hex
  refine ⟨t, ht, ?_⟩
  intro u hu
  funext j
  by_contra hne
  obtain ⟨x, hx⟩ := hchild j
  exact Set.disjoint_left.mp (hdisj (u j) (t j) hne)
    (hu j hx).2 (ht j hx).2

/-- For a periodic word, a fixed angle belongs to the entire limiting
footprint exactly when it belongs to the first-return footprint. -/
theorem periodic_fixed_in_first_iff_limit (D : X → X)
    (A : ℕ → Set X) (ha : Antitone A)
    (hb : ∀ n, BijOn D (A (n+1)) (A n))
    (θ : X) (hθ : D θ = θ) :
    θ ∈ A 1 ↔ θ ∈ ⋂ n, A n := by
  constructor
  · intro h1
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => exact ha (by omega) h1
    | succ n ih =>
      rw [periodic_trace_preimage D A ha hb n]
      refine ⟨h1, ?_⟩
      change D θ ∈ A n
      rw [hθ]
      exact ih
  · intro h
    exact mem_iInter.mp h 1

/-- The periodic cofinality test has no infinite-footprint membership
condition: a rank-one stable census and a first-return interior fixed
angle are necessary and sufficient. -/
theorem periodic_rank_fixed_cofinal_iff {s : ℕ} (D : X → X)
    (A : ℕ → Set X) (H : ℕ → ℝ) (t : Fin s → Fin s)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hb : ∀ n, BijOn D (A (n+1)) (A n)) (hD : Continuous D)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hrank : Nonempty (↥(Set.range (power t s)) ≃ ↥(⋂ k, A k))) :
    (∃ θ, PrimeEndSectorFilters.Cofinal A H θ) ↔
      (Set.range (power t s)).Subsingleton ∧
      (∃ θ, D θ = θ ∧ θ ∈ interior (A 1)) := by
  rw [periodic_rank_cofinal_iff D A H t ha hc hb hD hp hh hsmall hrank]
  constructor
  · rintro ⟨hs, θ, ht, hint⟩
    have hd : D θ ∈ ⋂ n, A n :=
      mem_iInter.mpr (fun n => (hb n).1 (mem_iInter.mp ht (n+1)))
    obtain ⟨e⟩ := hrank
    obtain ⟨i, hi⟩ := e.surjective ⟨D θ, hd⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨θ, ht⟩
    have he : i = j := Subtype.ext (hs i.property j.property)
    rw [he, hj] at hi
    exact ⟨hs, θ, (congrArg Subtype.val hi).symm, hint⟩
  · rintro ⟨hs, θ, hθ, hint⟩
    exact ⟨hs, θ, (periodic_fixed_in_first_iff_limit D A ha hb θ hθ).1
      (interior_subset hint), hint⟩

/-- On the canonical multiplicative unit-circle angle coordinate,
the fixed-angle test is a finite root-of-unity test. -/
theorem angular_fixed_iff_root_unity (D : X → X) (p : ℕ)
    (ζ : X → ℂ) (hζ : Function.Injective ζ)
    (hne : ∀ θ, ζ θ ≠ 0)
    (hpow : ∀ θ, ζ (D θ) = (ζ θ)^((2:ℕ)^p)) (θ : X) :
    D θ = θ ↔ (ζ θ)^((2:ℕ)^p-1) = 1 := by
  have hp : 0 < (2:ℕ)^p := by positivity
  have heq : (2:ℕ)^p = (2:ℕ)^p-1+1 := by omega
  constructor
  · intro h
    have he : (ζ θ)^((2:ℕ)^p) = ζ θ := by rw [← hpow θ, h]
    rw [heq, pow_succ] at he
    have hm : (ζ θ)^((2:ℕ)^p-1) * ζ θ = 1 * ζ θ := by
      simpa only [one_mul] using he
    exact mul_right_cancel₀ (hne θ) hm
  · intro h
    apply hζ
    rw [hpow θ, heq, pow_succ, h, one_mul]

/-- The physical periodic cofinality criterion becomes a finite
root-of-unity census once the external unit-circle coordinate is used. -/
theorem quadratic_periodic_native_finite_cofinality {s : ℕ} (c : ℂ) (p : ℕ)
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
      x ∈ pulledSector D A S n j → y ∈ pulledSector D A S n j → dist x y < ε)
    (hh : Antitone H) (hheight : ∀ ε > 0, ∃ n, H n < ε)
    (ζ : X → ℂ) (hζ : Function.Injective ζ)
    (hne : ∀ θ, ζ θ ≠ 0)
    (hpow : ∀ θ, ζ (D θ) = (ζ θ)^((2:ℕ)^p)) :
    (∃ θ, PrimeEndSectorFilters.Cofinal A H θ) ↔
      (Set.range (power t s)).Subsingleton ∧
      (∃ θ, (ζ θ)^((2:ℕ)^p-1) = 1 ∧ θ ∈ interior (A 1)) := by
  have hb (k : ℕ) : BijOn D (A (k+1)) (A k) := by
    apply quadratic_angular_branch_bijOn c p D ψ (A (k+1)) (A k)
      (H (k+1)) (hH _) hψ hconj (Q (k+1)) (Q k) (htrace _) _ (honto _) (hinj _)
    rw [← hscale k]
    exact htrace k
  obtain ⟨_, hrank, _⟩ := quadratic_periodic_native_rank c p D ψ A H Q S t
    ha hc hH hscale hD hψ hconj htrace honto hinj hroot hS hSne hSdisj hfirst hsmall
  rw [periodic_rank_fixed_cofinal_iff D A H t ha hc hb hD hH hh hheight hrank]
  constructor
  · rintro ⟨hs, θ, hθ, hint⟩
    exact ⟨hs, θ, (angular_fixed_iff_root_unity D p ζ hζ hne hpow θ).1 hθ, hint⟩
  · rintro ⟨hs, θ, hθ, hint⟩
    exact ⟨hs, θ, (angular_fixed_iff_root_unity D p ζ hζ hne hpow θ).2 hθ, hint⟩

end NativePrimeEndPeriodicRank
