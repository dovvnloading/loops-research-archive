import NativePrimeEndPeriodicRank

/-!
# Exact tail-rank criterion for arbitrary direct-decoration addresses

The rank of an infinite footprint is determined by low-rank finite blocks
occurring arbitrarily far along its address. A single early low-rank block
does not suffice: the root sector may contain several distinct limits.
-/

namespace NativePrimeEndTailRank

open Set
open QuadraticEscape LoopsDecorationCriticalCycle
open NativePrimeEndPeriodicRank

variable {X : Type*} [MetricSpace X]

/-- Exact bounded-rank criterion without any periodicity assumption.
Embedding in Fin r expresses the bound also when r = 0. -/
theorem angular_rank_le_iff_late_blocks (A : ℕ → Set X) (s r : ℕ)
    (B : ℕ → Fin s → Set X) (t : ℕ → Fin s → Fin s)
    (ha : Antitone A) (hc : ∀ k, IsClosed (A k))
    (hb : ∀ n j, IsCompact (B n j))
    (hstep : ∀ n j, B (n+1) j ⊆ B n (t n j))
    (hcover : ∀ n, A n = ⋃ j, B n j)
    (hne : ∀ n j, (B n j).Nonempty)
    (hdisj : ∀ n i j, i ≠ j → Disjoint (B n i) (B n j))
    (hsmall : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j x y,
      x ∈ B n j → y ∈ B n j → dist x y < ε) :
    Nonempty (↥(⋂ k, A k) ↪ Fin r) ↔
      ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        Nonempty (↥(Set.range (PrimeEndSectorRank.ancestor t n k)) ↪ Fin r) := by
  constructor
  · rintro ⟨e⟩ N
    obtain ⟨M, hM⟩ := PrimeEndSectorRank.exact_ancestor_rank A s B t
      ha hc hb hstep hcover hne hdisj hsmall
    let n := max N M
    obtain ⟨K, hK⟩ := hM n (le_max_right N M)
    obtain ⟨f⟩ := hK K le_rfl
    exact ⟨n, le_max_left N M, K, ⟨f.toEmbedding.trans e⟩⟩
  · intro h
    obtain ⟨N, hN⟩ := PrimeEndSectorRank.sectors_eventually_separate A s B
      (fun n => (hcover n).subset) hsmall
    obtain ⟨n, hn, k, ⟨e⟩⟩ := h N
    obtain ⟨f⟩ := PrimeEndSectorRank.live_sector_equiv A B n
      (hcover n).subset (hdisj n) (hN n hn)
    have hsub : PrimeEndSectorRank.live A B n ⊆
        Set.range (PrimeEndSectorRank.ancestor t n k) := by
      intro j hj
      rw [PrimeEndSectorRank.live_eq_ancestor_survivors A B t
        ha hc hb hstep hcover hne hdisj n] at hj
      exact mem_iInter.mp hj k
    let g : ↥(PrimeEndSectorRank.live A B n) ↪
        ↥(Set.range (PrimeEndSectorRank.ancestor t n k)) :=
      ⟨fun j => ⟨j.val, hsub j.property⟩, by
        intro i j he
        apply Subtype.ext
        exact congrArg (fun z : ↥(Set.range (PrimeEndSectorRank.ancestor t n k)) => z.val) he⟩
    exact ⟨(f.symm.toEmbedding.trans g).trans e⟩

/-- Exact transport across the two successive shifted addresses. -/
theorem shifted_sector_transport {s : ℕ} (D : X → X)
    (A C : ℕ → Set X) (S : Fin s → Set X)
    (hb : ∀ n, BijOn D (A (n+1)) (C n)) (n : ℕ) (j : Fin s) :
    D '' pulledSector D A S (n+1) j = pulledSector D C S n j := by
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

/-- All actual parent transitions are forced by the corresponding
first-return transitions on shifted addresses. -/
theorem tail_parent_transport {s : ℕ} (D : X → X)
    (A : ℕ → ℕ → Set X) (S : Fin s → Set X)
    (t : ℕ → Fin s → Fin s)
    (ha : ∀ a, Antitone (A a))
    (hb : ∀ a n, BijOn D (A a (n+1)) (A (a+1) n))
    (hfirst : ∀ a j, pulledSector D (A a) S 1 j ⊆
      pulledSector D (A a) S 0 (t a j)) :
    ∀ n a j, pulledSector D (A a) S (n+1) j ⊆
      pulledSector D (A a) S n (t (a+n) j) := by
  intro n
  induction n with
  | zero => intro a j; simpa using hfirst a j
  | succ n ih =>
    intro a j x hx
    have hxD : D x ∈ pulledSector D (A (a+1)) S (n+1) j := by
      rw [← shifted_sector_transport D (A a) (A (a+1)) S (hb a) (n+1) j]
      exact ⟨x, hx, rfl⟩
    have hDy := ih (a+1) j hxD
    rw [show a+1+n = a+(n+1) by omega] at hDy
    rw [← shifted_sector_transport D (A a) (A (a+1)) S (hb a)
      n (t (a+(n+1)) j)] at hDy
    obtain ⟨y, hy, he⟩ := hDy
    have hx1 : x ∈ A a 1 := ha a (by omega) hx.1
    have hy1 : y ∈ A a 1 := ha a (by omega) hy.1
    have hxy := (hb a 0).2.1 hx1 hy1 he.symm
    rw [hxy]
    exact hy

/-- The general late-block rank law for the actual exterior of the
quadratic cylinder family, including all shifted tails of an address.
The only sector transitions supplied are the geometric first-return
containments; all higher-depth incidences are derived. -/
theorem quadratic_native_tail_rank {s : ℕ} (c : ℂ) (p r : ℕ)
    (D : X → X) (ψ : X × ℝ → ℂ)
    (A : ℕ → ℕ → Set X) (H : ℕ → ℕ → ℝ)
    (Q : ℕ → ℕ → Set ℂ) (S : Fin s → Set X)
    (t : ℕ → Fin s → Fin s)
    (ha : ∀ a, Antitone (A a)) (hc : ∀ a n, IsCompact (A a n))
    (hH : ∀ a n, 0 < H a n)
    (hscale : ∀ a n, H (a+1) n = (2:ℝ)^p * H a (n+1))
    (hD : Continuous D)
    (hψ : InjOn ψ {u : X × ℝ | 0 < u.2})
    (hconj : ∀ u : X × ℝ, 0 < u.2 →
      orbit c p (ψ u) = ψ (D u.1, (2:ℝ)^p*u.2))
    (htrace : ∀ a n, Q a n \ filledLocus c =
      ψ '' PrimeEndSectorFilters.trace (A a n) (H a n))
    (honto : ∀ a n, orbit c p '' Q a (n+1) = Q (a+1) n)
    (hinj : ∀ a n, InjOn (orbit c p) (Q a (n+1)))
    (hroot : ∀ a, A a 0 = ⋃ j, S j)
    (hS : ∀ j, IsCompact (S j))
    (hSne : ∀ j, (S j).Nonempty)
    (hSdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hfirst : ∀ a j, pulledSector D (A a) S 1 j ⊆
      pulledSector D (A a) S 0 (t a j))
    (hsmall : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j x y,
      x ∈ pulledSector D (A 0) S n j →
      y ∈ pulledSector D (A 0) S n j → dist x y < ε) :
    Nonempty (↥(⋂ k, A 0 k) ↪ Fin r) ↔
      ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        Nonempty (↥(Set.range (PrimeEndSectorRank.ancestor t n k)) ↪ Fin r) := by
  have hb (a n : ℕ) : BijOn D (A a (n+1)) (A (a+1) n) := by
    apply quadratic_angular_branch_bijOn c p D ψ (A a (n+1)) (A (a+1) n)
      (H a (n+1)) (hH _ _) hψ hconj (Q a (n+1)) (Q (a+1) n)
      (htrace _ _) _ (honto _ _) (hinj _ _)
    rw [← hscale a n]
    exact htrace _ _
  have hmaps : ∀ n a, MapsTo (D^[n]) (A a n) (A (a+n) 0) := by
    intro n
    induction n with
    | zero => intro a x hx; simpa using hx
    | succ n ih =>
      intro a x hx
      rw [Function.iterate_succ_apply]
      have ht := ih (a+1) ((hb a n).1 hx)
      rw [show a+1+n = a+(n+1) by omega] at ht
      exact ht
  let B := pulledSector D (A 0) S
  have hcover (n : ℕ) : A 0 n = ⋃ j, B n j := by
    ext x
    constructor
    · intro hx
      have ht := hmaps n 0 hx
      rw [hroot] at ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨j, hx, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj.1
  have hcomp (n : ℕ) (j : Fin s) : IsCompact (B n j) :=
    (hc 0 n).inter_right ((hS j).isClosed.preimage (hD.iterate n))
  have hne : ∀ n a j, (pulledSector D (A a) S n j).Nonempty := by
    intro n
    induction n with
    | zero =>
      intro a j
      obtain ⟨x, hx⟩ := hSne j
      have hxA : x ∈ A a 0 := by
        rw [hroot]
        exact mem_iUnion.mpr ⟨j, hx⟩
      exact ⟨x, hxA, hx⟩
    | succ n ih =>
      intro a j
      have ht := ih (a+1) j
      rw [← shifted_sector_transport D (A a) (A (a+1)) S (hb a) n j] at ht
      obtain ⟨x, y, hy, _⟩ := ht
      exact ⟨y, hy⟩
  have hdisj (n : ℕ) (i j : Fin s) (hij : i ≠ j) : Disjoint (B n i) (B n j) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact Set.disjoint_left.mp (hSdisj i j hij) hi.2 hj.2
  have hstep (n : ℕ) (j : Fin s) : B (n+1) j ⊆ B n (t n j) := by
    simpa only [Nat.zero_add] using tail_parent_transport D A S t ha hb hfirst n 0 j
  exact angular_rank_le_iff_late_blocks (A 0) s r B t (ha 0)
    (fun n => (hc 0 n).isClosed) hcomp hstep hcover
    (fun n j => hne n 0 j) hdisj hsmall

/-- At rank one the finite criterion is precisely synchronization of
the parent maps arbitrarily far along the address. -/
theorem embedding_fin_one_iff {Y : Type*} (L : Set Y) :
    Nonempty (↥L ↪ Fin 1) ↔ L.Subsingleton := by
  constructor
  · rintro ⟨e⟩ x hx y hy
    have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Fin.ext
      have h1 := (e ⟨x, hx⟩).isLt
      have h2 := (e ⟨y, hy⟩).isLt
      omega
    exact congrArg Subtype.val (e.injective he)
  · intro h
    refine ⟨⟨fun _ => 0, ?_⟩⟩
    intro x y _
    exact Subtype.ext (h x.property y.property)

theorem ordinary_cofinality_iff_late_resets (A : ℕ → Set X) (H : ℕ → ℝ)
    (s : ℕ) (t : ℕ → Fin s → Fin s)
    (hc : ∀ n, IsCompact (A n)) (ha : Antitone A)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hne : (⋂ k, A k).Nonempty)
    (hrank : Nonempty (↥(⋂ k, A k) ↪ Fin 1) ↔
      ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        Nonempty (↥(Set.range (PrimeEndSectorRank.ancestor t n k)) ↪ Fin 1)) :
    (∃ θ, PrimeEndSectorFilters.Cofinal A H θ) ↔
      (∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
        (Set.range (PrimeEndSectorRank.ancestor t n k)).Subsingleton) ∧
      (∀ θ ∈ ⋂ k, A k, ∀ n, ∃ δ > 0, Metric.ball θ δ ⊆ A n) := by
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨x, hx⟩ := hne
    have hsub := PrimeEndSectorFilters.forward_forces_unique_angle A H θ hp hθ.1
    have hxθ : x = θ := mem_singleton_iff.mp (hsub hx)
    have ht : θ ∈ ⋂ k, A k := hxθ ▸ hx
    obtain ⟨heq, hint⟩ :=
      (PrimeEndSectorFilters.whole_trace_cofinal_iff A H θ hc ha hp hh hsmall ht).1 hθ
    have hs : (⋂ k, A k).Subsingleton := by
      rw [heq]
      exact Set.subsingleton_singleton
    have h := hrank.1 ((embedding_fin_one_iff _).2 hs)
    refine ⟨?_, ?_⟩
    · intro N
      obtain ⟨n, hn, k, hk⟩ := h N
      exact ⟨n, hn, k, (embedding_fin_one_iff _).1 hk⟩
    · intro y hy
      have hyθ : y = θ := mem_singleton_iff.mp (hsub hy)
      simpa only [hyθ] using hint
  · rintro ⟨hreset, hint⟩
    have hs : (⋂ k, A k).Subsingleton :=
      (embedding_fin_one_iff _).1 (hrank.2 (by
        intro N
        obtain ⟨n, hn, k, hk⟩ := hreset N
        exact ⟨n, hn, k, (embedding_fin_one_iff _).2 hk⟩))
    obtain ⟨θ, hθ⟩ := hne
    have heq : (⋂ k, A k) = {θ} := by
      ext x
      constructor
      · intro hx
        exact mem_singleton_iff.mpr (hs hx hθ)
      · intro hx
        exact (mem_singleton_iff.mp hx).symm ▸ hθ
    exact ⟨θ, (PrimeEndSectorFilters.whole_trace_cofinal_iff A H θ
      hc ha hp hh hsmall hθ).2 ⟨heq, hint θ hθ⟩⟩

end NativePrimeEndTailRank
