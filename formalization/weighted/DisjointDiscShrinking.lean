import QuadraticTwinMLC

/-!
# Disjoint discs of bounded shape force diameters to zero

This file treats only the words "with diameters tending to zero" in `H4_RIGIDITY`.

Let `C n` be plane sets inside one bounded set.  Suppose that for infinitely many `n` the set
`C n` contains an open disc of radius `r n > 0`, that these discs are pairwise disjoint, and
that `diam (C n) ≤ K * r n`.  The discs have finite total area, so the diameters along those
`n` tend to zero.  If the sets are also nested, all diameters tend to zero and the
intersection has at most one point.

For nested sets less is enough.  The disc in `C n` only has to be comparable with some set of the
sequence, which may come later: `diam (C m) ≤ K * r n` for some `m` depending on `n`.  So it is
enough that infinitely many rings `C n \ C (n + 1)` contain a disc of radius at least
`diam (C (n + 1)) / K`, whatever the shape of `C n`.  For measurable sets the areas of the rings
can replace the discs, and there is a geometric rate.

**What is not proved.**  The bound `diam (C n) ≤ K * r n` at infinitely many levels is the hard
dynamical input.  Here it is a hypothesis, the last field of `BoundedShapeOn`.  Nothing in this
file proves it, or one of its weaker versions, for puzzle pieces, renormalization domains or
parameter pieces.  `shape_bound_needed` shows that the conclusion can fail without it.

The disjointness of the discs is an input too.  `disjoint_discs_needed` shows that the conclusion
can fail without it.  By `tendsto_diam_iff_exists_disjoint_discs`, once infinitely many levels of
a nested bounded sequence have bounded shape, disjoint discs at infinitely many levels exist
exactly when the diameters tend to zero.

`H4_RIGIDITY` and MLC stay open.

The area argument is a standard packing argument.  It is not new.
-/

open Filter Topology MeasureTheory

namespace DisjointDiscShrinking

noncomputable section

/-! ## Area -/

private theorem area_ball (w : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.ball w s) = s ^ 2 * Real.pi := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs, ENNReal.coe_toReal, NNReal.coe_real_pi]

private theorem area_closedBall (w : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.closedBall w s) = s ^ 2 * Real.pi := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs, ENNReal.coe_toReal, NNReal.coe_real_pi]

/-- Pairwise disjoint discs inside a disc of radius `R` satisfy `∑ r i ^ 2 ≤ R ^ 2`. -/
theorem sum_sq_radius_le {ι : Type*} (F : Finset ι) (a : ι → ℂ) (r : ι → ℝ) (z : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hr : ∀ i ∈ F, 0 ≤ r i)
    (hdisc : ∀ i ∈ F, Metric.ball (a i) (r i) ⊆ Metric.closedBall z R)
    (hdisj : (F : Set ι).PairwiseDisjoint fun i => Metric.ball (a i) (r i)) :
    ∑ i ∈ F, r i ^ 2 ≤ R ^ 2 := by
  have hmul : (∑ i ∈ F, r i ^ 2) * Real.pi ≤ R ^ 2 * Real.pi := by
    calc
      (∑ i ∈ F, r i ^ 2) * Real.pi = ∑ i ∈ F, r i ^ 2 * Real.pi := Finset.sum_mul _ _ _
      _ = ∑ i ∈ F, volume.real (Metric.ball (a i) (r i)) :=
        Finset.sum_congr rfl fun i hi => (area_ball (a i) (hr i hi)).symm
      _ = volume.real (⋃ i ∈ F, Metric.ball (a i) (r i)) :=
        (measureReal_biUnion_finset (μ := volume) hdisj
          (fun i _ => Metric.isOpen_ball.measurableSet) fun i _ => measure_ball_lt_top.ne).symm
      _ ≤ volume.real (Metric.closedBall z R) :=
        measureReal_mono (Set.iUnion₂_subset hdisc) measure_closedBall_lt_top.ne
      _ = R ^ 2 * Real.pi := area_closedBall z hR
  exact le_of_mul_le_mul_right hmul Real.pi_pos

/-- Of pairwise disjoint discs in a bounded set, only finitely many have radius at least a given
`ε > 0`. -/
theorem finite_large_radius {ι : Type*} {a : ι → ℂ} {r : ι → ℝ} {S : Set ι} {B : Set ℂ}
    (hB : Bornology.IsBounded B) (hdisc : ∀ i ∈ S, Metric.ball (a i) (r i) ⊆ B)
    (hdisj : S.PairwiseDisjoint fun i => Metric.ball (a i) (r i)) {ε : ℝ} (hε : 0 < ε) :
    {i | i ∈ S ∧ ε ≤ r i}.Finite := by
  obtain ⟨R, hR, hBR⟩ := hB.subset_closedBall_lt 0 0
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (R ^ 2 / ε ^ 2)
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hF : ∀ i ∈ F, i ∈ S ∧ ε ≤ r i := fun i hi => hFsub (Finset.mem_coe.2 hi)
  have hsum : ∑ i ∈ F, r i ^ 2 ≤ R ^ 2 :=
    sum_sq_radius_le F a r 0 hR.le (fun i hi => hε.le.trans (hF i hi).2)
      (fun i hi => (hdisc i (hF i hi).1).trans hBR)
      (hdisj.subset fun i hi => (hF i (Finset.mem_coe.1 hi)).1)
  have hle : (N : ℝ) * ε ^ 2 ≤ R ^ 2 := by
    calc
      (N : ℝ) * ε ^ 2 = ∑ _i ∈ F, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ i ∈ F, r i ^ 2 :=
        Finset.sum_le_sum fun i hi => pow_le_pow_left₀ hε.le (hF i hi).2 2
      _ ≤ R ^ 2 := hsum
  exact absurd ((div_lt_iff₀ (pow_pos hε 2)).1 hN) (not_lt.2 hle)

/-! ## Discs of bounded shape -/

/-- For `i ∈ S` the plane set `C i` contains the open disc with centre `a i` and radius
`r i > 0`, these discs are pairwise disjoint, and the diameter of `C i` is at most `K * r i`.

For sets that come from dynamics the last field is the hard input.  It is not proved here. -/
structure BoundedShapeOn {ι : Type*} (C : ι → Set ℂ) (a : ι → ℂ) (r : ι → ℝ) (K : ℝ)
    (S : Set ι) : Prop where
  radius_pos : ∀ i ∈ S, 0 < r i
  disc_subset : ∀ i ∈ S, Metric.ball (a i) (r i) ⊆ C i
  discs_disjoint : S.PairwiseDisjoint fun i => Metric.ball (a i) (r i)
  diam_le : ∀ i ∈ S, Metric.diam (C i) ≤ K * r i

/-- Counting form.  Inside a disc of radius `R`, at most `(K * R / ε) ^ 2` of the sets have
diameter at least `ε`. -/
theorem card_mul_sq_le {ι : Type*} {C : ι → Set ℂ} {a : ι → ℂ} {r : ι → ℝ} {K : ℝ}
    {S : Set ι} (h : BoundedShapeOn C a r K S) {z : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hCR : ∀ i ∈ S, C i ⊆ Metric.closedBall z R) {ε : ℝ} (hε : 0 ≤ ε) (F : Finset ι)
    (hFS : ∀ i ∈ F, i ∈ S) (hFε : ∀ i ∈ F, ε ≤ Metric.diam (C i)) :
    (F.card : ℝ) * ε ^ 2 ≤ K ^ 2 * R ^ 2 := by
  have hsum : ∑ i ∈ F, r i ^ 2 ≤ R ^ 2 :=
    sum_sq_radius_le F a r z hR (fun i hi => (h.radius_pos i (hFS i hi)).le)
      (fun i hi => (h.disc_subset i (hFS i hi)).trans (hCR i (hFS i hi)))
      (h.discs_disjoint.subset fun i hi => hFS i (Finset.mem_coe.1 hi))
  calc
    (F.card : ℝ) * ε ^ 2 = ∑ _i ∈ F, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ F, K ^ 2 * r i ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ hε ((hFε i hi).trans (h.diam_le i (hFS i hi))) 2
    _ = K ^ 2 * ∑ i ∈ F, r i ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ K ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg K)

/-- Only finitely many of the sets have diameter at least a given `ε > 0`. -/
theorem finite_large_diam {ι : Type*} {C : ι → Set ℂ} {a : ι → ℂ} {r : ι → ℝ} {K : ℝ}
    {S : Set ι} (h : BoundedShapeOn C a r K S) {B : Set ℂ} (hB : Bornology.IsBounded B)
    (hCB : ∀ i ∈ S, C i ⊆ B) {ε : ℝ} (hε : 0 < ε) :
    {i | i ∈ S ∧ ε ≤ Metric.diam (C i)}.Finite := by
  obtain ⟨R, hR, hBR⟩ := hB.subset_closedBall_lt 0 0
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2 * R ^ 2 / ε ^ 2)
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hF : ∀ i ∈ F, i ∈ S ∧ ε ≤ Metric.diam (C i) := fun i hi =>
    hFsub (Finset.mem_coe.2 hi)
  have hle := card_mul_sq_le h hR.le (fun i hi => (hCB i hi).trans hBR) hε.le F
    (fun i hi => (hF i hi).1) fun i hi => (hF i hi).2
  rw [hFcard] at hle
  exact absurd ((div_lt_iff₀ (pow_pos hε 2)).1 hN) (not_lt.2 hle)

/-- For any index type: the diameters tend to zero along the indices in `S`. -/
theorem tendsto_diam_cofinite {ι : Type*} {C : ι → Set ℂ} {a : ι → ℂ} {r : ι → ℝ} {K : ℝ}
    {S : Set ι} (h : BoundedShapeOn C a r K S) {B : Set ℂ} (hB : Bornology.IsBounded B)
    (hCB : ∀ i ∈ S, C i ⊆ B) :
    Tendsto (fun i => Metric.diam (C i)) (cofinite ⊓ 𝓟 S) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  refine eventually_inf_principal.2 (eventually_cofinite.2 ?_)
  refine (finite_large_diam h hB hCB hε).subset fun i hi => ?_
  have hnot : ¬(i ∈ S → dist (Metric.diam (C i)) 0 < ε) := hi
  obtain ⟨hiS, hiε⟩ := Classical.not_imp.1 hnot
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hiε
  exact ⟨hiS, not_lt.1 hiε⟩

/-- For a sequence: the diameters tend to zero along the levels in `S`.  Nestedness is not
assumed. -/
theorem tendsto_diam_along {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ} {S : Set ℕ}
    (h : BoundedShapeOn C a r K S) {B : Set ℂ} (hB : Bornology.IsBounded B)
    (hCB : ∀ n ∈ S, C n ⊆ B) :
    Tendsto (fun n => Metric.diam (C n)) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  have hcof := tendsto_diam_cofinite h hB hCB
  rwa [Nat.cofinite_eq_atTop] at hcof

/-- For nested sets, infinitely many levels of bounded shape make all diameters tend to
zero. -/
theorem tendsto_diam_of_antitone {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ} {S : Set ℕ}
    (h : BoundedShapeOn C a r K S) (hS : S.Infinite) (hC : Antitone C)
    (hC0 : Bornology.IsBounded (C 0)) :
    Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) := by
  have halong := tendsto_diam_along h hC0 fun n _ => hC (Nat.zero_le n)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_inf_principal.1 (Metric.tendsto_nhds.1 halong ε hε))
  obtain ⟨m, hmS, hNm⟩ := hS.exists_gt N
  refine ⟨m, fun n hmn => ?_⟩
  have hm : dist (Metric.diam (C m)) 0 < ε := hN m hNm.le hmS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hm
  change dist (Metric.diam (C n)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  have hnm : C n ⊆ C m := hC hmn
  have hm0 : C m ⊆ C 0 := hC (Nat.zero_le m)
  exact (Metric.diam_mono hnm (hC0.subset hm0)).trans_lt hm

/-- Bounded sets whose diameters tend to zero have at most one common point. -/
theorem subsingleton_iInter_of_tendsto {C : ℕ → Set ℂ} (hbdd : ∀ n, Bornology.IsBounded (C n))
    (hlim : Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0)) : (⋂ n, C n).Subsingleton := by
  intro x hx y hy
  have hle : dist x y ≤ 0 := ge_of_tendsto' hlim fun n =>
    Metric.dist_le_diam_of_mem (hbdd n) (Set.mem_iInter.1 hx n) (Set.mem_iInter.1 hy n)
  exact dist_le_zero.1 hle

/-- The statement with all hypotheses written out.  Let `C n` lie in one bounded set and contain
pairwise disjoint discs of radius `r n > 0`, and let `diam (C n) ≤ K * r n` for infinitely many
`n`.  Then the diameters along those `n` tend to zero.  If `C` is also nested, all diameters
tend to zero and the intersection has at most one point.

The hypothesis `hshape` is the hard dynamical input.  It is assumed, not proved. -/
theorem tendsto_diam_of_frequently_bounded_shape {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ}
    {K : ℝ} {B : Set ℂ} (hB : Bornology.IsBounded B) (hCB : ∀ n, C n ⊆ B)
    (hr : ∀ n, 0 < r n) (hdisc : ∀ n, Metric.ball (a n) (r n) ⊆ C n)
    (hdisj : ∀ m n, m ≠ n → Disjoint (Metric.ball (a m) (r m)) (Metric.ball (a n) (r n)))
    (hshape : ∃ᶠ n in atTop, Metric.diam (C n) ≤ K * r n) :
    Tendsto (fun n => Metric.diam (C n))
        (atTop ⊓ 𝓟 {n | Metric.diam (C n) ≤ K * r n}) (𝓝 0) ∧
      (Antitone C → Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧
        (⋂ n, C n).Subsingleton) := by
  have h : BoundedShapeOn C a r K {n | Metric.diam (C n) ≤ K * r n} :=
    { radius_pos := fun n _ => hr n
      disc_subset := fun n _ => hdisc n
      discs_disjoint := fun m _ n _ hmn => hdisj m n hmn
      diam_le := fun n hn => hn }
  have hS : Set.Infinite {n | Metric.diam (C n) ≤ K * r n} :=
    Nat.frequently_atTop_iff_infinite.1 hshape
  refine ⟨tendsto_diam_along h hB fun n _ => hCB n, fun hC => ?_⟩
  have hlim := tendsto_diam_of_antitone h hS hC (hB.subset (hCB 0))
  exact ⟨hlim, subsingleton_iInter_of_tendsto (fun n => hB.subset (hCB n)) hlim⟩

/-- For nested sets the discs are pairwise disjoint as soon as each one avoids the next set. -/
theorem pairwiseDisjoint_of_subset_sdiff {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℕ}
    (hC : Antitone C) (hdisc : ∀ n ∈ S, Metric.ball (a n) (r n) ⊆ C n \ C (n + 1)) :
    S.PairwiseDisjoint fun n => Metric.ball (a n) (r n) := by
  have hlt : ∀ m ∈ S, ∀ n ∈ S, m < n →
      Disjoint (Metric.ball (a m) (r m)) (Metric.ball (a n) (r n)) := by
    intro m hm n hn hmn
    have hle : C n ⊆ C (m + 1) := hC (Nat.succ_le_of_lt hmn)
    refine Set.disjoint_left.2 fun x hxm hxn => ?_
    exact (hdisc m hm hxm).2 (hle (hdisc n hn hxn).1)
  intro m hm n hn hmn
  rcases lt_or_gt_of_ne hmn with hlt' | hgt
  · exact hlt m hm n hn hlt'
  · exact (hlt n hn m hm hgt).symm

/-! ## Nested sets: room instead of shape -/

/-- **Room version.**  Let `C n` be nested and bounded.  Let `C n` contain a disc of radius
`r n > 0` for every `n` in an infinite set `S`, with these discs pairwise disjoint, and let
`diam (C m) ≤ K * r n` for some `m` depending on `n`.  Then all diameters tend to zero and the
intersection has at most one point.

For `m = n` this is the shape bound.  A larger `m` asks for less. -/
theorem tendsto_diam_of_room {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ} {S : Set ℕ}
    (hS : S.Infinite) (hC : Antitone C) (hC0 : Bornology.IsBounded (C 0))
    (hr : ∀ n ∈ S, 0 < r n) (hdisc : ∀ n ∈ S, Metric.ball (a n) (r n) ⊆ C n)
    (hdisj : S.PairwiseDisjoint fun n => Metric.ball (a n) (r n))
    (hroom : ∀ n ∈ S, ∃ m, Metric.diam (C m) ≤ K * r n) :
    Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧ (⋂ n, C n).Subsingleton := by
  have hsub : ∀ i j : ℕ, i ≤ j → C j ⊆ C i := fun i j hij => hC hij
  have hbdd : ∀ n, Bornology.IsBounded (C n) := fun n =>
    hC0.subset (hsub 0 n (Nat.zero_le n))
  have hlim : Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have hK : 0 < |K| + 1 := by linarith [abs_nonneg K]
    have hKle : K ≤ |K| + 1 := by linarith [le_abs_self K]
    have hfin := finite_large_radius (a := a) (r := r) (S := S) hC0
      (fun n hn => (hdisc n hn).trans (hsub 0 n (Nat.zero_le n))) hdisj (div_pos hε hK)
    obtain ⟨n, hnS, hn⟩ : ∃ n ∈ S, r n < ε / (|K| + 1) := by
      by_contra hnone
      refine hS (hfin.subset fun n hnS => ⟨hnS, not_lt.1 fun hlt => ?_⟩)
      exact hnone ⟨n, hnS, hlt⟩
    obtain ⟨m, hm⟩ := hroom n hnS
    refine ⟨m, fun k hmk => ?_⟩
    change dist (Metric.diam (C k)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
    calc
      Metric.diam (C k) ≤ Metric.diam (C m) := Metric.diam_mono (hsub m k hmk) (hbdd m)
      _ ≤ K * r n := hm
      _ ≤ (|K| + 1) * r n := mul_le_mul_of_nonneg_right hKle (hr n hnS).le
      _ < ε := (lt_div_iff₀' hK).1 hn
  exact ⟨hlim, subsingleton_iInter_of_tendsto hbdd hlim⟩

/-- **Room around the next set.**  Let `C n` be nested and bounded.  If infinitely many rings
`C n \ C (n + 1)` contain a disc of radius `r n > 0` with `diam (C (n + 1)) ≤ K * r n`, then all
diameters tend to zero and the intersection has at most one point.  Nothing is asked about the
shape of `C n`.

For pieces coming from dynamics this is still a hard input.  It is assumed here. -/
theorem tendsto_diam_of_room_around_next {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ}
    {S : Set ℕ} (hS : S.Infinite) (hC : Antitone C) (hC0 : Bornology.IsBounded (C 0))
    (hr : ∀ n ∈ S, 0 < r n) (hdisc : ∀ n ∈ S, Metric.ball (a n) (r n) ⊆ C n \ C (n + 1))
    (hroom : ∀ n ∈ S, Metric.diam (C (n + 1)) ≤ K * r n) :
    Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧ (⋂ n, C n).Subsingleton :=
  tendsto_diam_of_room (a := a) (r := r) hS hC hC0 hr (fun n hn _ hx => (hdisc n hn hx).1)
    (pairwiseDisjoint_of_subset_sdiff hC hdisc) fun n hn => ⟨n + 1, hroom n hn⟩

/-! ## Disjoint discs are needed, and they are all that is needed -/

/-- Room for a smaller disc.  If `D` is bounded and has diameter at most `s / 4`, then the disc of
radius `s` about `w` contains a disc of radius `s / 4` that avoids `D`. -/
theorem exists_disc_avoiding {D : Set ℂ} (hD : Bornology.IsBounded D) (w : ℂ) {s : ℝ}
    (hs : 0 < s) (hdiam : Metric.diam D ≤ s / 4) :
    ∃ b : ℂ, Metric.ball b (s / 4) ⊆ Metric.ball w s \ D := by
  by_cases hmeet : ∃ y ∈ D, dist y w < s / 4
  · obtain ⟨y, hyD, hyw⟩ := hmeet
    obtain ⟨b, hbw⟩ : ∃ b : ℂ, dist b w = 3 / 4 * s := by
      refine ⟨w + ((3 / 4 * s : ℝ) : ℂ), ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left]
      exact Complex.norm_of_nonneg (by positivity)
    refine ⟨b, fun x hx => ?_⟩
    have hxb : dist x b < s / 4 := Metric.mem_ball.1 hx
    refine ⟨Metric.mem_ball.2 ?_, fun hxD => ?_⟩
    · have h1 : dist x w ≤ dist x b + dist b w := dist_triangle x b w
      linarith
    · have h1 : dist b w ≤ dist b x + dist x w := dist_triangle b x w
      have h2 : dist x w ≤ dist x y + dist y w := dist_triangle x y w
      have h3 : dist x y ≤ Metric.diam D := Metric.dist_le_diam_of_mem hD hxD hyD
      have h4 : dist b x = dist x b := dist_comm b x
      linarith
  · refine ⟨w, fun x hx => ?_⟩
    have hxw : dist x w < s / 4 := Metric.mem_ball.1 hx
    exact ⟨Metric.mem_ball.2 (by linarith), fun hxD => hmeet ⟨x, hxD, hxw⟩⟩

/-- **Converse.**  Let `C n` be nested and bounded with diameters tending to zero, and let `C n`
contain a disc of radius `r n > 0` with `diam (C n) ≤ K * r n` for every `n` in an infinite set
`S`.  Then infinitely many levels in `S` carry pairwise disjoint discs of a quarter of the
radius. -/
theorem exists_boundedShape_of_tendsto {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ}
    {S : Set ℕ} (hS : S.Infinite) (hC : Antitone C) (hC0 : Bornology.IsBounded (C 0))
    (hr : ∀ n ∈ S, 0 < r n) (hdisc : ∀ n ∈ S, Metric.ball (a n) (r n) ⊆ C n)
    (hshape : ∀ n ∈ S, Metric.diam (C n) ≤ K * r n)
    (hlim : Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0)) :
    ∃ (T : Set ℕ) (b : ℕ → ℂ), T ⊆ S ∧ T.Infinite ∧
      BoundedShapeOn C b (fun n => r n / 4) (4 * K) T := by
  have hsub : ∀ m n : ℕ, m ≤ n → C n ⊆ C m := fun m n hmn => hC hmn
  have hbdd : ∀ n, Bornology.IsBounded (C n) := fun n =>
    hC0.subset (hsub 0 n (Nat.zero_le n))
  have hnext : ∀ n, ∃ m, n ∈ S → m ∈ S ∧ n < m ∧ Metric.diam (C m) ≤ r n / 4 := by
    intro n
    by_cases hn : n ∈ S
    · have hpos : 0 < r n / 4 := div_pos (hr n hn) (by norm_num)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (r n / 4) hpos
      obtain ⟨m, hmS, hm⟩ := hS.exists_gt (max n N)
      have hsmall : dist (Metric.diam (C m)) 0 < r n / 4 :=
        hN m ((le_max_right n N).trans hm.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hsmall
      exact ⟨m, fun _ => ⟨hmS, (le_max_left n N).trans_lt hm, hsmall.le⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose f hf using hnext
  have hroom : ∀ n, ∃ b : ℂ, n ∈ S →
      Metric.ball b (r n / 4) ⊆ Metric.ball (a n) (r n) \ C (f n) := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨b, hb⟩ := exists_disc_avoiding (hbdd (f n)) (a n) (hr n hn) (hf n hn).2.2
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose b hb using hroom
  obtain ⟨n₀, hn₀⟩ := hS.nonempty
  obtain ⟨s, hs0, hsucc⟩ : ∃ s : ℕ → ℕ, s 0 = n₀ ∧ ∀ j, s (j + 1) = f (s j) :=
    ⟨fun j => f^[j] n₀, rfl, fun j => Function.iterate_succ_apply' f j n₀⟩
  have hsS : ∀ j, s j ∈ S := by
    intro j
    induction j with
    | zero =>
      rw [hs0]
      exact hn₀
    | succ j ih =>
      rw [hsucc]
      exact (hf (s j) ih).1
  have hmono : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    rw [hsucc]
    exact (hf (s j) (hsS j)).2.1
  have hinC : ∀ j, Metric.ball (b (s j)) (r (s j) / 4) ⊆ C (s j) := fun j x hx =>
    hdisc (s j) (hsS j) (hb (s j) (hsS j) hx).1
  have hlt : ∀ i j, i < j →
      Disjoint (Metric.ball (b (s i)) (r (s i) / 4)) (Metric.ball (b (s j)) (r (s j) / 4)) := by
    intro i j hij
    have hle : f (s i) ≤ s j := by
      rw [← hsucc]
      exact hmono.monotone (Nat.succ_le_of_lt hij)
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    exact (hb (s i) (hsS i) hxi).2 (hsub _ _ hle (hinC j hxj))
  refine ⟨Set.range s, b, ?_, Set.infinite_range_of_injective hmono.injective, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hsS j
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact div_pos (hr (s j) (hsS j)) (by norm_num)
    · rintro _ ⟨j, rfl⟩
      exact hinC j
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rcases lt_trichotomy i j with h | h | h
      · exact hlt i j h
      · exact absurd (congrArg s h) hij
      · exact (hlt j i h).symm
    · rintro _ ⟨j, rfl⟩
      have hquarter : 4 * K * (r (s j) / 4) = K * r (s j) := by ring
      change Metric.diam (C (s j)) ≤ 4 * K * (r (s j) / 4)
      rw [hquarter]
      exact hshape (s j) (hsS j)

/-- Let infinitely many levels of a nested bounded sequence have bounded shape.  Then the diameters
tend to zero exactly when infinitely many of these levels carry pairwise disjoint discs, of a
quarter of the radius.  So the disjointness in `BoundedShapeOn` is a real input. -/
theorem tendsto_diam_iff_exists_disjoint_discs {C : ℕ → Set ℂ} {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ}
    {S : Set ℕ} (hS : S.Infinite) (hC : Antitone C) (hC0 : Bornology.IsBounded (C 0))
    (hr : ∀ n ∈ S, 0 < r n) (hdisc : ∀ n ∈ S, Metric.ball (a n) (r n) ⊆ C n)
    (hshape : ∀ n ∈ S, Metric.diam (C n) ≤ K * r n) :
    Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ↔
      ∃ (T : Set ℕ) (b : ℕ → ℂ), T ⊆ S ∧ T.Infinite ∧
        BoundedShapeOn C b (fun n => r n / 4) (4 * K) T := by
  constructor
  · exact exists_boundedShape_of_tendsto hS hC hC0 hr hdisc hshape
  · rintro ⟨T, b, -, hT, h⟩
    exact tendsto_diam_of_antitone h hT hC hC0

/-! ## Nested sets: area instead of discs -/

private theorem area_split {A B : Set ℂ} (hBA : B ⊆ A) (hB : MeasurableSet B)
    (hA : Bornology.IsBounded A) :
    volume.real B + volume.real (A \ B) = volume.real A := by
  have h : volume.real (A ∩ B) + volume.real (A \ B) = volume.real A :=
    measureReal_inter_add_sdiff hB hA.measure_lt_top.ne
  rwa [Set.inter_eq_self_of_subset_right hBA] at h

private theorem area_le_diam_sq {A : Set ℂ} (hA : Bornology.IsBounded A) :
    volume.real A ≤ Real.pi * Metric.diam A ^ 2 := by
  rcases A.eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · rw [hempty, measureReal_empty]
    exact mul_nonneg Real.pi_pos.le (sq_nonneg _)
  · have hsub : A ⊆ Metric.closedBall x (Metric.diam A) := fun y hy =>
      Metric.mem_closedBall.2 (Metric.dist_le_diam_of_mem hA hy hx)
    calc
      volume.real A ≤ volume.real (Metric.closedBall x (Metric.diam A)) :=
        measureReal_mono hsub measure_closedBall_lt_top.ne
      _ = Metric.diam A ^ 2 * Real.pi := area_closedBall x Metric.diam_nonneg
      _ = Real.pi * Metric.diam A ^ 2 := mul_comm _ _

private theorem sum_area_sdiff {C : ℕ → Set ℂ} (hC : Antitone C)
    (hmeas : ∀ n, MeasurableSet (C n)) (hC0 : Bornology.IsBounded (C 0)) (n : ℕ) :
    (∑ i ∈ Finset.range n, volume.real (C i \ C (i + 1))) + volume.real (C n) =
      volume.real (C 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, zero_add]
  | succ n ih =>
    have hstep : C (n + 1) ⊆ C n := hC (Nat.le_succ n)
    have hn0 : C n ⊆ C 0 := hC (Nat.zero_le n)
    have hsplit := area_split hstep (hmeas (n + 1)) (hC0.subset hn0)
    rw [Finset.sum_range_succ]
    linarith

/-- **Area test.**  Let `C n` be nested bounded measurable plane sets, and let `m n` be any choice
of indices.  If `∑ area (C n \ C (n + 1)) / diam (C (m n)) ^ 2` diverges, then all diameters tend
to zero and the intersection has at most one point.  With `m n = n` each ring is compared with the
set it lies in, and with `m n = n + 1` it is compared with the set inside it.  No disc and no
uniform constant is needed.

For pieces coming from dynamics the divergence is the hard input.  It is assumed here. -/
theorem tendsto_diam_of_not_summable_area {C : ℕ → Set ℂ} (hC : Antitone C)
    (hmeas : ∀ n, MeasurableSet (C n)) (hC0 : Bornology.IsBounded (C 0)) (m : ℕ → ℕ)
    (hsum : ¬Summable fun n => volume.real (C n \ C (n + 1)) / Metric.diam (C (m n)) ^ 2) :
    Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧ (⋂ n, C n).Subsingleton := by
  have hsub : ∀ i j : ℕ, i ≤ j → C j ⊆ C i := fun i j hij => hC hij
  have hbdd : ∀ n, Bornology.IsBounded (C n) := fun n =>
    hC0.subset (hsub 0 n (Nat.zero_le n))
  have hanti : Antitone fun n => Metric.diam (C n) := fun i j hij =>
    Metric.diam_mono (hsub i j hij) (hbdd i)
  have hbelow : BddBelow (Set.range fun n => Metric.diam (C n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Metric.diam_nonneg
  obtain ⟨δ, hlim, hδle, hδ⟩ : ∃ δ : ℝ,
      Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 δ) ∧
        (∀ n, δ ≤ Metric.diam (C n)) ∧ 0 ≤ δ :=
    ⟨⨅ n, Metric.diam (C n), tendsto_atTop_ciInf hanti hbelow, fun n => ciInf_le hbelow n,
      le_ciInf fun n => Metric.diam_nonneg⟩
  have hzero : δ = 0 := by
    by_contra hne
    have hpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne)
    refine hsum (summable_of_sum_range_le (c := volume.real (C 0) / δ ^ 2)
      (fun n => div_nonneg measureReal_nonneg (sq_nonneg _)) fun n => ?_)
    have htotal : ∑ i ∈ Finset.range n, volume.real (C i \ C (i + 1)) ≤ volume.real (C 0) := by
      have hsplit := sum_area_sdiff hC hmeas hC0 n
      have hnonneg : 0 ≤ volume.real (C n) := measureReal_nonneg
      linarith
    calc
      ∑ i ∈ Finset.range n, volume.real (C i \ C (i + 1)) / Metric.diam (C (m i)) ^ 2 ≤
          ∑ i ∈ Finset.range n, volume.real (C i \ C (i + 1)) / δ ^ 2 :=
        Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left measureReal_nonneg
          (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le (hδle (m i)) 2)
      _ = (∑ i ∈ Finset.range n, volume.real (C i \ C (i + 1))) / δ ^ 2 :=
        (Finset.sum_div _ _ _).symm
      _ ≤ volume.real (C 0) / δ ^ 2 := div_le_div_of_nonneg_right htotal (sq_nonneg δ)
  rw [hzero] at hlim
  exact ⟨hlim, subsingleton_iInter_of_tendsto hbdd hlim⟩

/-- A disc of radius `s` inside `E` and the bound `diam A ≤ K * s` give the area bound with
constant `π / K ^ 2`.  With `E = C n \ C (n + 1)` and `A = C (n + 1)`, room around the next set
gives the hypothesis of `diam_sq_le_geometric`. -/
theorem area_bound_of_disc {A E : Set ℂ} (hE : Bornology.IsBounded E) {w : ℂ} {s K : ℝ}
    (hK : 0 < K) (hs : 0 ≤ s) (hdisc : Metric.ball w s ⊆ E)
    (hdiam : Metric.diam A ≤ K * s) :
    Real.pi / K ^ 2 * Metric.diam A ^ 2 ≤ volume.real E := by
  have hsq : Metric.diam A ^ 2 ≤ K ^ 2 * s ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ Metric.diam_nonneg hdiam 2
  calc
    Real.pi / K ^ 2 * Metric.diam A ^ 2 ≤ Real.pi / K ^ 2 * (K ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg Real.pi_pos.le (sq_nonneg K))
    _ = s ^ 2 * Real.pi := by
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hK.ne'), mul_comm]
    _ = volume.real (Metric.ball w s) := (area_ball w hs).symm
    _ ≤ volume.real E := measureReal_mono hdisc hE.measure_lt_top.ne

/-- **Geometric rate.**  Let `C n` be nested bounded measurable plane sets, let `c > 0`, and let
the ring `C (s j) \ C (s j + 1)` have area at least `c * diam (C (s j + 1)) ^ 2` at the `k + 1`
levels `s 0 < s 1 < … < s k`.  After level `s k` the squared diameter is at most
`area (C 0) / (c * (1 + c / π) ^ k)`.  The constants are not optimal. -/
theorem diam_sq_le_geometric {C : ℕ → Set ℂ} (hC : Antitone C)
    (hmeas : ∀ n, MeasurableSet (C n)) (hC0 : Bornology.IsBounded (C 0)) {c : ℝ} (hc : 0 < c)
    {s : ℕ → ℕ} (hs : StrictMono s) {k n : ℕ}
    (harea : ∀ j ≤ k, c * Metric.diam (C (s j + 1)) ^ 2 ≤ volume.real (C (s j) \ C (s j + 1)))
    (hkn : s k < n) :
    Metric.diam (C n) ^ 2 ≤ volume.real (C 0) / (c * (1 + c / Real.pi) ^ k) := by
  have hsub : ∀ i j : ℕ, i ≤ j → C j ⊆ C i := fun i j hij => hC hij
  have hbdd : ∀ n, Bornology.IsBounded (C n) := fun n =>
    hC0.subset (hsub 0 n (Nat.zero_le n))
  have hq : 0 < 1 + c / Real.pi := add_pos zero_lt_one (div_pos hc Real.pi_pos)
  have hstep : ∀ j, j ≤ k →
      (1 + c / Real.pi) * volume.real (C (s j + 1)) ≤ volume.real (C (s j)) := by
    intro j hjk
    have hsplit := area_split (hsub (s j) (s j + 1) (Nat.le_succ _)) (hmeas (s j + 1))
      (hbdd (s j))
    have hfrac : c / Real.pi * volume.real (C (s j + 1)) ≤
        c * Metric.diam (C (s j + 1)) ^ 2 := by
      calc
        c / Real.pi * volume.real (C (s j + 1)) ≤
            c / Real.pi * (Real.pi * Metric.diam (C (s j + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (area_le_diam_sq (hbdd (s j + 1)))
            (div_nonneg hc.le Real.pi_pos.le)
        _ = c * Metric.diam (C (s j + 1)) ^ 2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
    have hexpand : (1 + c / Real.pi) * volume.real (C (s j + 1)) =
        volume.real (C (s j + 1)) + c / Real.pi * volume.real (C (s j + 1)) := by ring
    have hj := harea j hjk
    rw [hexpand]
    linarith
  have hind : ∀ j, j ≤ k →
      (1 + c / Real.pi) ^ j * volume.real (C (s j)) ≤ volume.real (C 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      exact measureReal_mono (hsub 0 (s 0) (Nat.zero_le _)) hC0.measure_lt_top.ne
    | succ j ih =>
      intro hjk
      have hjk' : j ≤ k := Nat.le_of_succ_le hjk
      have hlt : s j < s (j + 1) := hs (Nat.lt_succ_self j)
      have hnext : s j + 1 ≤ s (j + 1) := Nat.succ_le_of_lt hlt
      have hmono : volume.real (C (s (j + 1))) ≤ volume.real (C (s j + 1)) :=
        measureReal_mono (hsub _ _ hnext) (hbdd _).measure_lt_top.ne
      calc
        (1 + c / Real.pi) ^ (j + 1) * volume.real (C (s (j + 1))) ≤
            (1 + c / Real.pi) ^ (j + 1) * volume.real (C (s j + 1)) :=
          mul_le_mul_of_nonneg_left hmono (pow_pos hq _).le
        _ = (1 + c / Real.pi) ^ j * ((1 + c / Real.pi) * volume.real (C (s j + 1))) := by ring
        _ ≤ (1 + c / Real.pi) ^ j * volume.real (C (s j)) :=
          mul_le_mul_of_nonneg_left (hstep j hjk') (pow_pos hq _).le
        _ ≤ volume.real (C 0) := ih hjk'
  have hring : volume.real (C (s k) \ C (s k + 1)) ≤ volume.real (C (s k)) :=
    measureReal_mono (fun x hx => hx.1) (hbdd (s k)).measure_lt_top.ne
  have hdiam : Metric.diam (C n) ≤ Metric.diam (C (s k + 1)) :=
    Metric.diam_mono (hsub _ _ (Nat.succ_le_of_lt hkn)) (hbdd _)
  have hsq : c * Metric.diam (C n) ^ 2 ≤ c * Metric.diam (C (s k + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.diam_nonneg hdiam 2) hc.le
  rw [le_div_iff₀ (mul_pos hc (pow_pos hq k))]
  calc
    Metric.diam (C n) ^ 2 * (c * (1 + c / Real.pi) ^ k) =
        (1 + c / Real.pi) ^ k * (c * Metric.diam (C n) ^ 2) := by ring
    _ ≤ (1 + c / Real.pi) ^ k * volume.real (C (s k)) :=
      mul_le_mul_of_nonneg_left ((hsq.trans (harea k le_rfl)).trans hring) (pow_pos hq k).le
    _ ≤ volume.real (C 0) := hind k le_rfl

/-! ## Three examples -/

/-- The closed disc of radius `ρ + 2⁻ⁿ` about `0`. -/
def ringPiece (ρ : ℝ) (n : ℕ) : Set ℂ := Metric.closedBall 0 (ρ + (1 / 2) ^ n)

/-- The centre of a disc in the ring between `ringPiece ρ (n + 1)` and `ringPiece ρ n`. -/
def ringCentre (ρ : ℝ) (n : ℕ) : ℂ := ((ρ + 3 / 4 * (1 / 2) ^ n : ℝ) : ℂ)

/-- The radius of that disc. -/
def ringRadius (n : ℕ) : ℝ := (1 / 2) ^ n / 4

private theorem ringRadius_pos (n : ℕ) : 0 < ringRadius n := by
  unfold ringRadius
  positivity

private theorem ringPiece_antitone (ρ : ℝ) : Antitone (ringPiece ρ) := by
  intro m n hmn
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  change Metric.closedBall (0 : ℂ) (ρ + (1 / 2) ^ n) ⊆ Metric.closedBall 0 (ρ + (1 / 2) ^ m)
  exact Metric.closedBall_subset_closedBall (by linarith)

private theorem norm_of_mem_ringDisc {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ} {w : ℂ}
    (hw : w ∈ Metric.ball (ringCentre ρ n) (ringRadius n)) :
    ρ + (1 / 2) ^ (n + 1) < ‖w‖ ∧ ‖w‖ < ρ + (1 / 2) ^ n := by
  have hcentre : ‖ringCentre ρ n‖ = ρ + 3 / 4 * (1 / 2) ^ n := by
    unfold ringCentre
    exact Complex.norm_of_nonneg (by positivity)
  have hdist : ‖w - ringCentre ρ n‖ < (1 / 2) ^ n / 4 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.1 hw
  have h1 : ‖w‖ - ‖ringCentre ρ n‖ ≤ ‖w - ringCentre ρ n‖ := norm_sub_norm_le _ _
  have h2 : ‖ringCentre ρ n‖ - ‖w‖ ≤ ‖w - ringCentre ρ n‖ := by
    rw [norm_sub_rev w]
    exact norm_sub_norm_le _ _
  rw [hcentre] at h1 h2
  rw [pow_succ]
  constructor <;> linarith

private theorem ringDisc_subset {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    Metric.ball (ringCentre ρ n) (ringRadius n) ⊆ ringPiece ρ n := by
  intro w hw
  change w ∈ Metric.closedBall (0 : ℂ) (ρ + (1 / 2) ^ n)
  exact mem_closedBall_zero_iff.2 (norm_of_mem_ringDisc hρ hw).2.le

private theorem ringDiscs_disjoint {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun n =>
      Metric.ball (ringCentre ρ n) (ringRadius n) := by
  refine pairwiseDisjoint_of_subset_sdiff (ringPiece_antitone ρ) fun n _ w hw => ?_
  refine ⟨ringDisc_subset hρ n hw, fun hnext => ?_⟩
  have hle : ‖w‖ ≤ ρ + (1 / 2) ^ (n + 1) := mem_closedBall_zero_iff.1 hnext
  exact absurd hle (not_le.2 (norm_of_mem_ringDisc hρ hw).1)

/-- The hypotheses can be met, so the results above are not vacuous: the closed discs of radius
`2⁻ⁿ` about `0` satisfy them with `K = 8` at every level, and they meet only in `0`. -/
theorem exists_shrinking_model :
    ∃ (C : ℕ → Set ℂ) (a : ℕ → ℂ) (r : ℕ → ℝ), Antitone C ∧ Bornology.IsBounded (C 0) ∧
      BoundedShapeOn C a r 8 Set.univ ∧ (⋂ n, C n) = {0} := by
  have hbdd : ∀ n, Bornology.IsBounded (ringPiece 0 n) := fun n => Metric.isBounded_closedBall
  have hshape : BoundedShapeOn (ringPiece 0) (ringCentre 0) ringRadius 8 Set.univ :=
    { radius_pos := fun n _ => ringRadius_pos n
      disc_subset := fun n _ => ringDisc_subset le_rfl n
      discs_disjoint := ringDiscs_disjoint le_rfl
      diam_le := by
        intro n _
        have hnonneg : (0 : ℝ) ≤ 0 + (1 / 2) ^ n := add_nonneg le_rfl (by positivity)
        have hdiam : Metric.diam (ringPiece 0 n) ≤ 2 * (0 + (1 / 2) ^ n) :=
          Metric.diam_closedBall hnonneg
        have hradius : 2 * (0 + (1 / 2 : ℝ) ^ n) = 8 * ringRadius n := by
          unfold ringRadius
          ring
        exact hdiam.trans hradius.le }
  have hlim := tendsto_diam_of_antitone hshape Set.infinite_univ (ringPiece_antitone 0) (hbdd 0)
  refine ⟨ringPiece 0, ringCentre 0, ringRadius, ringPiece_antitone 0, hbdd 0, hshape, ?_⟩
  refine (subsingleton_iInter_of_tendsto hbdd hlim).eq_singleton_of_mem
    (Set.mem_iInter.2 fun n => ?_)
  have hnonneg : (0 : ℝ) ≤ 0 + (1 / 2) ^ n := add_nonneg le_rfl (by positivity)
  exact Metric.mem_closedBall_self hnonneg

/-- The shape bound cannot be dropped.  The closed discs of radius `1 + 2⁻ⁿ` about `0` are nested
and bounded and contain pairwise disjoint discs of positive radius, but their diameters do not
tend to zero and their intersection has more than one point. -/
theorem shape_bound_needed :
    ∃ (C : ℕ → Set ℂ) (a : ℕ → ℂ) (r : ℕ → ℝ), Antitone C ∧ Bornology.IsBounded (C 0) ∧
      (∀ n, 0 < r n) ∧ (∀ n, Metric.ball (a n) (r n) ⊆ C n) ∧
      (∀ m n, m ≠ n → Disjoint (Metric.ball (a m) (r m)) (Metric.ball (a n) (r n))) ∧
      ¬Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧ ¬(⋂ n, C n).Subsingleton := by
  have hbdd : ∀ n, Bornology.IsBounded (ringPiece 1 n) := fun n => Metric.isBounded_closedBall
  have hmem : ∀ w : ℂ, ‖w‖ ≤ 1 → w ∈ ⋂ n, ringPiece 1 n := by
    intro w hw
    refine Set.mem_iInter.2 fun n => ?_
    change w ∈ Metric.closedBall (0 : ℂ) (1 + (1 / 2) ^ n)
    have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hnot : ¬(⋂ n, ringPiece 1 n).Subsingleton := by
    intro hsub
    have h01 : (0 : ℂ) = 1 := hsub (hmem 0 (by simp)) (hmem 1 (by simp))
    exact zero_ne_one h01
  exact ⟨ringPiece 1, ringCentre 1, ringRadius, ringPiece_antitone 1, hbdd 0, ringRadius_pos,
    ringDisc_subset zero_le_one,
    fun m n hmn => ringDiscs_disjoint zero_le_one (Set.mem_univ m) (Set.mem_univ n) hmn,
    fun hlim => hnot (subsingleton_iInter_of_tendsto hbdd hlim), hnot⟩

/-- Disjointness of the discs cannot be dropped either.  Take the closed unit disc for every `C n`.
It contains the open unit disc and has diameter at most `2`, so the shape bound holds at every
level with `K = 2`, but nothing shrinks. -/
theorem disjoint_discs_needed :
    ∃ (C : ℕ → Set ℂ) (a : ℕ → ℂ) (r : ℕ → ℝ), Antitone C ∧ Bornology.IsBounded (C 0) ∧
      (∀ n, 0 < r n) ∧ (∀ n, Metric.ball (a n) (r n) ⊆ C n) ∧
      (∀ n, Metric.diam (C n) ≤ 2 * r n) ∧
      ¬Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0) ∧ ¬(⋂ n, C n).Subsingleton := by
  have hbdd : ∀ _ : ℕ, Bornology.IsBounded (Metric.closedBall (0 : ℂ) 1) := fun _ =>
    Metric.isBounded_closedBall
  have hnot : ¬(⋂ _ : ℕ, Metric.closedBall (0 : ℂ) 1).Subsingleton := by
    intro hsub
    have h0 : (0 : ℂ) ∈ ⋂ _ : ℕ, Metric.closedBall (0 : ℂ) 1 :=
      Set.mem_iInter.2 fun _ => mem_closedBall_zero_iff.2 (by simp)
    have h1 : (1 : ℂ) ∈ ⋂ _ : ℕ, Metric.closedBall (0 : ℂ) 1 :=
      Set.mem_iInter.2 fun _ => mem_closedBall_zero_iff.2 (by simp)
    have h01 : (0 : ℂ) = 1 := hsub h0 h1
    exact zero_ne_one h01
  exact ⟨fun _ => Metric.closedBall 0 1, fun _ => 0, fun _ => 1, fun _ _ _ => le_rfl,
    Metric.isBounded_closedBall, fun _ => one_pos, fun _ => Metric.ball_subset_closedBall,
    fun _ => Metric.diam_closedBall zero_le_one,
    fun hlim => hnot (subsingleton_iInter_of_tendsto hbdd hlim), hnot⟩

/-! ## The archive's Mandelbrot set -/

/-- **Conditional.**  Let `P n` be nested bounded pieces of the parameter plane whose traces on
the Mandelbrot set are connected neighborhoods of `c`, and let the diameters of the pieces tend
to zero.  Then the pieces meet only in `c`, and the traces are a decreasing neighborhood basis at
`c` whose diameters tend to zero.  This is the conclusion that `H4_RIGIDITY` asks for at `c`.  Its
hypothesis on marked towers is not formalized here. -/
theorem connected_basis_of_tendsto_diam (c : QuadraticTwinMLC.mandelbrot) {P : ℕ → Set ℂ}
    (hP : Antitone P) (hP0 : Bornology.IsBounded (P 0))
    (hnhds : ∀ n, (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot) ∈ 𝓝 c)
    (hconn : ∀ n, IsConnected (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot))
    (hlim : Tendsto (fun n => Metric.diam (P n)) atTop (𝓝 0)) :
    (⋂ n, P n) = {(c : ℂ)} ∧
      (𝓝 c).HasAntitoneBasis
        (fun n => (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot)) ∧
      Tendsto (fun n => Metric.diam (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot))
        atTop (𝓝 0) ∧
      ∀ U ∈ 𝓝 c, ∃ W ∈ 𝓝 c, IsConnected W ∧ W ⊆ U := by
  have hbdd : ∀ n, Bornology.IsBounded (P n) := by
    intro n
    have hn0 : P n ⊆ P 0 := hP (Nat.zero_le n)
    exact hP0.subset hn0
  have hmem : ∀ n, (c : ℂ) ∈ P n := fun n => Set.mem_preimage.1 (mem_of_mem_nhds (hnhds n))
  have hsmall : ∀ U ∈ 𝓝 c, ∃ n,
      (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot) ⊆ U := by
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    have hlt : dist (Metric.diam (P N)) 0 < ε := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hlt
    refine ⟨N, fun x hx => hball ?_⟩
    change dist (x : ℂ) (c : ℂ) < ε
    exact (Metric.dist_le_diam_of_mem (hbdd N) (Set.mem_preimage.1 hx) (hmem N)).trans_lt hlt
  have hbasis : (𝓝 c).HasAntitoneBasis
      (fun n => (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot)) := by
    refine ⟨⟨fun U => ⟨fun hU => ?_, ?_⟩⟩, fun m n hmn => Set.preimage_mono (hP hmn)⟩
    · obtain ⟨n, hn⟩ := hsmall U hU
      exact ⟨n, trivial, hn⟩
    · rintro ⟨n, -, hn⟩
      exact mem_of_superset (hnhds n) hn
  have htrace : ∀ n, Metric.diam (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot) ≤
      Metric.diam (P n) := by
    intro n
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy => ?_
    change dist (x : ℂ) (y : ℂ) ≤ Metric.diam (P n)
    exact Metric.dist_le_diam_of_mem (hbdd n) (Set.mem_preimage.1 hx) (Set.mem_preimage.1 hy)
  refine ⟨?_, hbasis, squeeze_zero (fun n => Metric.diam_nonneg) htrace hlim, fun U hU => ?_⟩
  · exact (subsingleton_iInter_of_tendsto hbdd hlim).eq_singleton_of_mem
      (Set.mem_iInter.2 hmem)
  · obtain ⟨n, hn⟩ := hsmall U hU
    exact ⟨_, hnhds n, hconn n, hn⟩

/-- **Conditional.**  The same conclusion from bounded shape at infinitely many levels.  Three
inputs are assumed and proved nowhere in this file: the pieces and their connected traces, the
disjoint discs, and the bound `diam (P n) ≤ K * r n`. -/
theorem connected_basis_of_boundedShape (c : QuadraticTwinMLC.mandelbrot) {P : ℕ → Set ℂ}
    {a : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ} {S : Set ℕ} (h : BoundedShapeOn P a r K S)
    (hS : S.Infinite) (hP : Antitone P) (hP0 : Bornology.IsBounded (P 0))
    (hnhds : ∀ n, (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot) ∈ 𝓝 c)
    (hconn : ∀ n, IsConnected (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot)) :
    (⋂ n, P n) = {(c : ℂ)} ∧
      (𝓝 c).HasAntitoneBasis
        (fun n => (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot)) ∧
      Tendsto (fun n => Metric.diam (Subtype.val ⁻¹' P n : Set QuadraticTwinMLC.mandelbrot))
        atTop (𝓝 0) ∧
      ∀ U ∈ 𝓝 c, ∃ W ∈ 𝓝 c, IsConnected W ∧ W ⊆ U :=
  connected_basis_of_tendsto_diam c hP hP0 hnhds hconn (tendsto_diam_of_antitone h hS hP hP0)

end

end DisjointDiscShrinking
